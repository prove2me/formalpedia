-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P13.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:06:19.041279+00:00
-- url     : https://prove2.me/submissions/1e856293-92b9-459d-b732-0eabda6c530d

import Definitions.hex_55.hex_f9.Def_QAlgorithms_Papers_Independent_Intake100_P13

namespace QAlgorithms.Papers.Independent.Intake100.P13

open Set Filter Topology Bornology

noncomputable section

universe u v w

theorem proposition_4_1
    {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (C : Set V) (hC : C.Nonempty) (hClosed : IsClosed C) (hConvex : Convex ℝ C) :
    let R : Set V := {x | ∀ c ∈ C, c + x ∈ C}
    (IsClosed (R) ∧ Convex ℝ (R) ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x ∈ R, t • x ∈ R) ∧
    R = {x | ∃ (t : ℕ → ℝ) (c : ℕ → V),
      (∀ n, c n ∈ C) ∧ Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 ≤ t n) ∧
        Tendsto (fun n => t n • c n) atTop (𝓝 x)} ∧
    (∀ c ∈ C, ∀ x : V,
      (∀ t : ℝ, 0 ≤ t → c + t • x ∈ C) → x ∈ R) ∧
    (Bornology.IsVonNBounded ℝ C → R = {0}) := by
  intro R
  obtain ⟨c₀, hc₀⟩ := hC
  -- helper: for c in C, x in R, a>=0, y in C: a*y + (1-a)*c in C ??? use convex segment
  -- (1) IsClosed R
  have hclosedR : IsClosed R := by
    have hR_eq : R = ⋂ (c : V) (_ : c ∈ C), (fun x : V => c + x) ⁻¹' C := by
      ext x
      simp only [mem_iInter, mem_preimage]
      rfl
    rw [hR_eq]
    apply isClosed_iInter
    intro c
    apply isClosed_iInter
    intro _
    exact hClosed.preimage (continuous_const.add continuous_id)
  -- (2) Convex R
  have hconvexR : Convex ℝ R := by
    intro x hx y hy a b ha hb hab
    intro c hc
    -- a*x + b*y added to c: = a*(c+x)+b*(c+y) since a+b=1
    have h1 : c + x ∈ C := hx c hc
    have h2 : c + y ∈ C := hy c hc
    have := hConvex h1 h2 ha hb hab
    -- this : a • (c+x) + b • (c+y) ∈ C
    have heq : a • (c + x) + b • (c + y) = c + (a • x + b • y) := by
      rw [smul_add, smul_add]
      have hcc : a • c + b • c = c := by
        rw [← add_smul, hab, one_smul]
      -- rearr
      calc a • c + a • x + (b • c + b • y) = (a • c + b • c) + (a • x + b • y) := by abel
        _ = c + (a • x + b • y) := by rw [hcc]
    rwa [heq] at this
  -- (3) scaling
  have hscaleR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ R, t • x ∈ R := by
    intro t ht x hx c hc
    -- c + t*x : if t>=1 use ? convex: (1/t)*c? Actually use induction-ish: c+tx = (1/(1+t))? Let's do segment trick:
    -- For t=0 trivial. For t>0: consider? c + t x = ?
    -- Use: (c + (1+t?)...) Use convexity with points c+x and c: (s)*(c+x)+(1-s)*c = c + s x for s in [0,1]
    -- For t>1: write c + t x = (c + x) + (t-1)x ... not directly. Use scaling by n then convex as above but need general:
    -- Claim: forall n:N, n*x in R by induction: c+ n x = (c+x)+(n-1)x and c+x in C ...
    -- General real t: use convex combination: if 0<=t<=1 segment. If t>=1, let u=1/t in [0,1], then u*x in R, then need iterate?
    -- Better: prove by: for any s>=0, s•x in R using: c + s x = ((c+x) + (something))? Use: let n = ceil?
    -- Alternative direct convex: for t>=0, pick point: a = 1/(1+t) in (0,1], then consider (c + (1+t) x?) circular.
    -- Use identity: c + t x = (1/(1+t)) * ((1+t)c + t(1+t)x?) no.
    -- Standard: recession cone is cone: prove n•x in R for nat n by induction, then for real t choose n>t? then t x = (t/n) • (n x) and t/n in [0,1] segment from c to c+ n x.
    have hnat : ∀ n : ℕ, (n : ℝ) • x ∈ R := by
      intro n
      induction n with
      | zero => simp; intro c hc; simpa using hc
      | succ n ih =>
        intro c hc
        have h1 : c + x ∈ C := hx c hc
        have h2 : c + (n : ℝ) • x ∈ C := ih c hc
        -- c + (n+1)•x = (c+x) + n•x? need c+x in C as base with n•x: = (c+x)+ n•x = c + (n+1)x ; but ih requires base in C: apply ih to (c+x)
        have h3 : (c + x) + (n : ℝ) • x ∈ C := ih (c + x) h1
        have heq : (c + x) + (n : ℝ) • x = c + ((n : ℝ) + 1) • x := by
          rw [add_smul, one_smul]; abel
        have heq2 : ((n + 1 : ℕ) : ℝ) • x = ((n : ℝ) + 1) • x := by push_cast; ring_nf
        rw [heq] at h3
        rwa [heq2]  -- goal c + ↑(n+1)•x ∈ C ; heq2 rewrites?
    -- now general t
    by_cases ht0 : t = 0
    · subst ht0; simpa using hc
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, t < n := exists_nat_gt t
      have hnR : (n : ℝ) • x ∈ R := hnat n
      have hn0pos : 0 < n := by by_contra hcon; push Not at hcon; interval_cases n; simp at hn; linarith
      have htn : t / n ∈ Set.Icc (0:ℝ) 1 := by
        constructor
        · apply div_nonneg ht (le_of_lt (by exact_mod_cast hn0pos : (0:ℝ) < n))
        · rw [div_le_one (by exact_mod_cast hn0pos)]
          have : t ≤ n := le_of_lt hn
          exact this
      -- c + t•x = (1 - t/n)•c + (t/n)•(c + n•x)
      have h1 : c + x ∈ C := hx c hc
      have h2 : c + (n : ℝ) • x ∈ C := hnR c hc
      set s := t / (n : ℝ) with hs
      have hs0 : 0 ≤ s := htn.1
      have hs1 : s ≤ 1 := htn.2
      have hconv := hConvex hc h2 (by linarith [hs1] : (0:ℝ) ≤ 1 - s) hs0 (by ring)
      have heq : (1 - s) • c + s • (c + (n : ℝ) • x) = c + t • x := by
        rw [smul_add]
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn0pos)
        have hss : s • ((n : ℝ) • x) = t • x := by
          rw [hs, smul_smul]
          field_simp
        calc (1 - s) • c + (s • c + s • ((n : ℝ) • x)) = ((1 - s) • c + s • c) + t • x := by rw [hss]; abel
          _ = c + t • x := by rw [sub_smul, one_smul]; abel
      rwa [heq] at hconv
  refine ⟨⟨hclosedR, hconvexR, hscaleR⟩, ?_, ?_, ?_⟩
  · -- clause 2: R = sequential closure form
    ext x
    constructor
    · intro hxR
      -- take c n = c0 + (n+1)•x ??? Wait need t n • c n → x with t n →0.
      -- Choose t n = 1/(n+1), c n = (n+1) •? No c n must be in C: c n = c0 + (n+1)•x in C by R (iterate). Then t n • c n = t n • c0 + x → x. Works! t n • ((n+1)•x)=x.
      refine ⟨fun n => ((n : ℝ) + 1)⁻¹, fun n => c₀ + ((n : ℝ) + 1) • x, ?_, ?_, ?_, ?_⟩
      · intro n
        -- c0 + (n+1)•x ∈ C : (n+1) real scaling via hscaleR applied? hscaleR gives (n+1)•x ∈ R, so c0 + ... ∈ C
        have := hxR c₀ hc₀
        -- use hscaleR (n+1) hxR then apply
        exact hscaleR ((n:ℝ)+1) (by positivity) x hxR c₀ hc₀
      · -- Tendsto (fun n => ((n+1):ℝ)⁻¹) atTop (𝓝 0)
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
        exact tendsto_inv_atTop_zero.comp h1
      · intro n; positivity
      · -- Tendsto (fun n => ((n+1)⁻¹) • (c0 + (n+1)•x)) → x
        have heq : ∀ n : ℕ, (((n : ℝ) + 1)⁻¹) • (c₀ + ((n : ℝ) + 1) • x) = (((n : ℝ) + 1)⁻¹) • c₀ + x := by
          intro n
          rw [smul_add, smul_smul]
          have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt (by
            have hnn : (0:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.zero_le n
            linarith)
          rw [inv_mul_cancel₀ hne, one_smul]
        simp_rw [heq]
        have htend : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹) • c₀) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
          simpa using h1.smul_const c₀
        simpa using htend.add_const x
    · rintro ⟨t, c, hcC, ht0, ht_nn, hlim⟩
      -- show x ∈ R: fix c'∈C. Need c'+x∈C. Use closedness + convexity approximation?
      -- For each n, t n • c n → x. Want c' + x ∈ C.
      -- Convex combo: (1 - t n) • c' + (t n) • c n ??? That tends to c', not helpful.
      -- Use: for each n with t n ≤1, point p_n = (something) : c' + t n • c n = ?
      -- Write c' + t•cn = (1-t)•c' + t•(c'??) Hmm: t•cn + (1-t)•c' not.
      -- Trick: c' + t_n c_n = [ (c' + c_n?) ...] Use convex with points c' and cn scaled: Let s_n = t n.
      -- p_n := (1-s_n)•c' + s_n•c_n ??? → c' . Not.
      -- Instead use large scaling: For fixed m, (c' + (1?) ) Use: q_n = ??? We want approximate c'+x by points in C: q_n = (1 - t_n)•c' + t_n•c_n ??? equals approx c'.
      -- Correct trick: c' + t_n c_n = (1/(1+?))... Consider r_n = (c' + t_n c_n)/(1?) Convex combo of c' and c_n gives (1-t_n)c' + t_n c_n ∈ C (if t_n∈[0,1]). Then (c' + t_n c_n) is NOT that.
      -- But: c' + t_n c_n = [(1-t_n)c' + t_n c_n] + t_n c' . Not in C directly.
      -- Use recession characterization via: for any fixed λ>0 small, λ(c'+ t_n c_n) + (1-λ)c' = c' + λ t_n c_n ∈ C (convex). Then let n→∞ gives c'+ λ x ∈ C for all λ∈[0,1] (closed). Then take λ=1? gives c'+x. Wait λ=1 gives previous.
      -- Actually segment from c' (λ=0) to ... : point c' + λ t_n c_n = (1-λ t_n?) Let's find convex combo giving c' + λ t_n c_n: = (1-λ t_n)•c' + λ t_n • c_n ??? = c' - λ t_n c' + λ t_n c_n ≠.
      -- = λ•(t_n c_n + c') + (1-λ)c' needs t_n c_n + c' ∈ C circular.
      -- Alternative combo: (1-t_n)•(something) ...
      -- Use point: (c' + t_n•c_n) : write as convex combo of c' (?) and (c' + (1/t_n) c_n)?? no.
      -- Standard proof: seq characterization uses scaling up: c' + x = lim (c' + t_n c_n) and each c'+t_n c_n ∈ C because = (1-t_n)•c' + t_n•(c'??) Let's solve: want weights a,b a+b=1, a•p + b•q = c' + t c_n with p,q ∈ C. Take p=c', q = c' + c_n? not in C.
      -- Take p = c', q = c_n: a c' + b c_n = c' + t c_n => b=t, a=1-t => a c' = (1-t)c' ≠ c'. Off by t c'.
      -- Take p such that ... Use c' + t c_n = (1+t?)... Consider (1/(1+t))•? : ((1)/(1+t))•(c' + (1+t) t c_n) no.
      -- Hmm maybe use: c' + t_n c_n ∈ C via: = ( (1-t_n)/(1) )... Let’s use two-step: first show c' + t_n c_n ∈ C using convex combo of c' and c_n and ... wait c_n ∈ C arbitrary, t_n→0, t_n c_n→x does NOT imply c'+x∈C in general? Counterexample? C closed convex, c_n→∞ direction x, c'+x should be in recession: indeed (1-t_n)c' + t_n c_n ∈ C, call d_n. Then c' + t_n c_n = d_n + t_n c'. Not obviously.
      -- But use: c' + x = lim [ (1-t_n) c' + t_n c_n + t_n c' ]... no.
      -- Use larger: For each n, point e_n = (1/(1+t_n))•(c' + t_n c_n) + (t_n/(1+t_n))•c' ??? = (c' + t_n c_n + t_n c')/(1+t_n) messy.
      -- Alternative approach: show x satisfies clause3 property then apply? circular (clause3 is ∀c', (∀t≥0, c'+t x∈C)→x∈R) that's opposite direction.
      -- Direct: fix c'. For each n, if t_n=0 then t_n c_n=0. Consider points p_n = (1 - t_n)•c' + t_n•c_n ∈ C eventually (t_n≤1). Then (p_n - (1-t_n)c')/t_n = c_n. Not.
      -- Use closedness under scaling limit: c' + t_n c_n = limit m→∞ of convex combos? For fixed n, c' + t_n c_n = lim_{k} (1-1/k)•(c' + t_n c_n) + (1/k)•c' ??? trivial.
      -- Key identity: c' + t c_n = (1/(1+t))•[ (1+t)c' + t(1+t)c_n ] /? Let A = c' + (1+t)•(t c_n)?? no.
      -- Solve convex combo of c' and c_n with scaling factor: points in C are convex combos; c'+t c_n is affine combo of c' and c_n with coefficients (1, t) sum 1+t. So c'+t c_n = (1+t)•[ (1/(1+t))c' + (t/(1+t))c_n ]. Inside brackets ∈ C (convex). So need (1+t)•(point in C) ∈ C - false generally (C not cone).
      -- So need use c' arbitrary but fixed: choose instead combo of c' (as p_n?) Wait use points: c' ∈ C, and c_n ∈ C. Consider q_n = (1 - 1/(n))... Hmm.
      -- Standard recession seq proof: x ∈ R iff ∃ c_n∈C, t_n↓0, t_n c_n→x. Proof of (⇐): fix c∈C. Then (1-t_n)c + t_n c_n ∈ C. Also t_n c_n → x. Need c+x. Note (1-t_n)c + t_n c_n = c + t_n(c_n - c) → c + x iff t_n c_n → x?? t_n(c_n-c)= t_n c_n - t_n c → x - 0 = x. YES! Because t_n→0, t_n•c→0. Great.
      intro c' hc'
      have ht_le : ∀ᶠ n in atTop, t n ≤ 1 := by
        have := ht0.eventually (eventually_le_nhds (zero_lt_one))
        -- Tendsto t atTop (𝓝 0), set {y | y ≤1} ∈ 𝓝 0? Iic 1 is nhds since 0<1
        exact this
      have hlim' : Tendsto (fun n => (1 - t n) • c' + (t n) • c n) atTop (𝓝 (c' + x)) := by
        have h1 : Tendsto (fun n => (1 - t n) • c') atTop (𝓝 c') := by
          have : Tendsto (fun n => (1 - t n)) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub ht0
          simpa using this.smul_const c'
        simpa using h1.add hlim
      have hevent : ∀ᶠ n in atTop, (1 - t n) • c' + (t n) • c n ∈ C := by
        filter_upwards [ht_le] with n hn1
        exact hConvex hc' (hcC n) (by linarith) (ht_nn n) (by ring)
      exact hClosed.mem_of_tendsto hlim' hevent
  · -- clause 3
    intro c hc x hall
    intro c' hc'
    -- hall: ∀t≥0, c + t•x ∈ C. Need c' + x ∈ C.
    -- Convex trick: c' + x = (1/(1+1))? Use t=1 gives c+x. Need transfer base.
    -- Use segment: for s∈[0,1], points: (1-s)•c' + s•(c + (1/s)•x)?? Let t>0 large: (1-1/t)•c' + (1/t)•(c + t•x) = c' + (1/t)(c - c' + t x)?? compute: = c' - (1/t)c' + (1/t)c + x → c'+x. And each term: (1-1/t)•c' + (1/t)•(c+t•x) ∈ C for t≥1 by convexity (c+t x ∈C by hall, c'∈C). Limit t→∞ (sequence n) gives c'+x ∈ C by closed.
    have hlim : Tendsto (fun n : ℕ => (1 - ((n:ℝ)+1)⁻¹) • c' + (((n:ℝ)+1)⁻¹) • (c + (((n:ℝ)+1)) • x)) atTop (𝓝 (c' + x)) := by
      have htendinv : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun n : ℕ => (1 - ((n:ℝ)+1)⁻¹) • c') atTop (𝓝 c') := by
        have : Tendsto (fun n : ℕ => (1 - ((n:ℝ)+1)⁻¹)) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub htendinv
        simpa using this.smul_const c'
      have h2 : Tendsto (fun n : ℕ => (((n:ℝ)+1)⁻¹) • (c + ((n:ℝ)+1) • x)) atTop (𝓝 x) := by
        have heq : ∀ n : ℕ, (((n:ℝ)+1)⁻¹) • (c + ((n:ℝ)+1) • x) = (((n:ℝ)+1)⁻¹) • c + x := by
          intro n; rw [smul_add, smul_smul, inv_mul_cancel₀ (by positivity : ((n:ℝ)+1) ≠ 0), one_smul]
        simp_rw [heq]
        simpa using (htendinv.smul_const c).add_const x
      simpa using h1.add h2
    have hevent : ∀ n : ℕ, (1 - ((n:ℝ)+1)⁻¹) • c' + (((n:ℝ)+1)⁻¹) • (c + ((n:ℝ)+1) • x) ∈ C := by
      intro n
      have htnn : (0:ℝ) ≤ ((n:ℝ)+1)⁻¹ := by positivity
      have htn1 : ((n:ℝ)+1)⁻¹ ≤ 1 := by
        exact inv_le_one_of_one_le₀ (by simp [Nat.cast_nonneg (α := ℝ) (n := n)])
      exact hConvex hc' (hall ((n:ℝ)+1) (by positivity)) (by linarith) htnn (by ring)
    exact hClosed.mem_of_tendsto hlim (Eventually.of_forall hevent)
  · -- clause 4: bounded => R={0}
    intro hbd
    ext x
    constructor
    · intro hxR
      show x = 0
      by_contra hxne
      have hxclosed : IsClosed ({x} : Set V) := isClosed_singleton
      have hcompl : ({x} : Set V)ᶜ ∈ 𝓝 (0 : V) := by
        have hopen : IsOpen ({x} : Set V)ᶜ := hxclosed.isOpen_compl
        apply hopen.mem_nhds
        exact fun h => hxne h.symm
      have hcont : Continuous (fun p : V × V => p.1 - p.2) := continuous_fst.sub continuous_snd
      have hpre : (fun p : V × V => p.1 - p.2) ⁻¹' ({x} : Set V)ᶜ ∈ 𝓝 ((0 : V), (0 : V)) := by
        have hc := hcont.tendsto ((0 : V), (0 : V))
        apply hc
        simpa using hcompl
      obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := mem_nhds_prod_iff.mp hpre
      have hW : U₁ ∩ U₂ ∈ 𝓝 (0 : V) := inter_mem hU₁ hU₂
      open scoped Pointwise in
      have habs : Absorbs ℝ (U₁ ∩ U₂) C := hbd hW
      -- choose sequence a n = n+1 large with inclusion eventually: use tendsto along atTop via cobounded pullback
      -- Tendsto (fun n:ℕ => (n:ℝ)+1) atTop (cobounded ℝ)
      have htendc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop (cobounded ℝ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
        refine h1.congr' (Eventually.of_forall fun n => ?_)
        simp [abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)]
      have hev : ∀ᶠ n : ℕ in atTop, C ⊆ ((n : ℝ) + 1) • (U₁ ∩ U₂) := htendc.eventually habs
      have htendinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • c₀) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        simpa using h1.smul_const c₀
      have hevU₁ : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ • c₀ ∈ U₁ := htendinv0.eventually hU₁
      have hevU₂ : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ • c₀ ∈ U₂ := htendinv0.eventually hU₂
      obtain ⟨n, hnC, hnU₁, hnU₂⟩ := (hev.and (hevU₁.and hevU₂)).exists
      -- c₀ + (n+1)•x ∈ C ⊆ (n+1)•W, so ∃ w∈W, (n+1)•w = c₀+(n+1)•x, hence w = (n+1)⁻¹•c₀ + x
      have hmemC : c₀ + ((n : ℝ) + 1) • x ∈ C := hscaleR ((n : ℝ) + 1) (by
        have hnn : (0:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.zero_le n
        linarith) x hxR c₀ hc₀
      have hw := hnC hmemC
      simp only [mem_smul_set] at hw
      obtain ⟨w, hwW, hw_eq⟩ := hw
      have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt (by
            have hnn : (0:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.zero_le n
            linarith)
      have hwval : w = ((n : ℝ) + 1)⁻¹ • c₀ + x := by
        have h2 : w = ((n : ℝ) + 1)⁻¹ • (c₀ + ((n : ℝ) + 1) • x) := by
          rw [← hw_eq, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [h2, smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul]
      -- w ∈ U₁ ∩ U₂, so w ∈ U₁ and (n+1)⁻¹•c₀ ∈ U₂, hence w - ((n+1)⁻¹•c₀) = x ∈ {x}ᶜ contradiction via hsub
      have hw₁ : w ∈ U₁ := hwW.1
      have hdiff : w - (((n : ℝ) + 1)⁻¹ • c₀) ∈ ({x} : Set V)ᶜ := by
        have hmem : (w, ((n : ℝ) + 1)⁻¹ • c₀) ∈ (fun p : V × V => p.1 - p.2) ⁻¹' ({x} : Set V)ᶜ :=
          hsub (Set.mem_prod.mpr ⟨hw₁, hnU₂⟩)
        exact hmem
      rw [hwval] at hdiff
      simp only [add_sub_cancel_left] at hdiff
      exact hdiff rfl
    · intro hx
      simp only [mem_singleton_iff] at hx
      subst hx
      intro c hc
      simpa using hc

end
end QAlgorithms.Papers.Independent.Intake100.P13


universe u

open Topology

theorem solution
    {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (C : Set V) (hC : C.Nonempty) (hClosed : IsClosed C) (hConvex : Convex ℝ C) :
    let R : Set V := {x | ∀ c ∈ C, c + x ∈ C}
    (IsClosed (R) ∧ Convex ℝ (R) ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x ∈ R, t • x ∈ R) ∧
    R = {x | ∃ (t : ℕ → ℝ) (c : ℕ → V),
      (∀ n, c n ∈ C) ∧ Filter.Tendsto t Filter.atTop (𝓝 0) ∧ (∀ n, 0 ≤ t n) ∧
        Filter.Tendsto (fun n => t n • c n) Filter.atTop (𝓝 x)} ∧
    (∀ c ∈ C, ∀ x : V,
      (∀ t : ℝ, 0 ≤ t → c + t • x ∈ C) → x ∈ R) ∧
    (Bornology.IsVonNBounded ℝ C → R = {0}) :=
  QAlgorithms.Papers.Independent.Intake100.P13.proposition_4_1 C hC hClosed hConvex
