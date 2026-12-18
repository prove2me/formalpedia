-- Prove2me | solution 1 for RandQLDPCGV.proposition_5_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:25:42.409483+00:00
-- url     : https://prove2.me/submissions/0197b419-5cfb-4b52-baa7-fc734c914ed4

import Mathlib
import Definitions.hex_b2.hex_12.Def_RandQLDPCGV_AEL
import Theorems.hex_c3.hex_fd.Thm_RandQLDPCGV_lemma_5_6

open RandQLDPCGV
namespace P57

variable {p : ℕ}

lemma symp_apply {ι : Type*} [Fintype ι] (v w : QV p ι) :
    symp v w = ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1) := rfl

lemma symp_antisymm {ι : Type*} [Fintype ι] (v w : QV p ι) : symp v w = - symp w v := by
  rw [symp_apply, symp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma symp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : QV p ι) (i : ι)
    (x : ZMod p × ZMod p) : symp v (Pi.single i x) = (v i).1 * x.2 - (v i).2 * x.1 := by
  rw [symp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma symp_nondeg {ι : Type*} [Fintype ι] :
    (symp : LinearMap.BilinForm (ZMod p) (QV p ι)).Nondegenerate := by
  classical
  have left : ∀ v : QV p ι, (∀ w, symp v w = 0) → v = 0 := by
    intro v hv
    funext i
    have h1 := hv (Pi.single i (0, 1))
    have h2 := hv (Pi.single i (1, 0))
    rw [symp_single] at h1 h2
    simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    ext
    · simpa using h1
    · simpa using h2
  refine ⟨left, fun w hw => left w fun v => ?_⟩
  rw [symp_antisymm, hw v, neg_zero]

lemma finrank_QV [Fact p.Prime] {ι : Type*} [Fintype ι] :
    Module.finrank (ZMod p) (QV p ι) = 2 * Fintype.card ι := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod]
  ring

lemma finrank_sympPerp [Fact p.Prime] {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) :
    Module.finrank (ZMod p) (sympPerp L) = 2 * Fintype.card ι - Module.finrank (ZMod p) L := by
  have := LinearMap.BilinForm.finrank_orthogonal (symp_nondeg (p := p) (ι := ι)) L
  rw [finrank_QV] at this
  exact this

lemma mem_sympPerp {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    v ∈ sympPerp L ↔ ∀ u ∈ L, symp u v = 0 := Iff.rfl

lemma finrank_le_of_isotropic [Fact p.Prime] {ι : Type*} [Fintype ι]
    (W : Submodule (ZMod p) (QV p ι)) (hW : IsIsotropic W) :
    Module.finrank (ZMod p) W ≤ Fintype.card ι := by
  have h1 := Submodule.finrank_mono hW
  rw [finrank_sympPerp] at h1
  omega

lemma mem_innerSum {κ ν : Type*} [Fintype κ] [Fintype ν] (L : κ → Submodule (ZMod p) (QV p ν))
    (v : QV p (κ × ν)) : v ∈ innerSum L ↔ ∀ i, block v i ∈ L i := by
  simp only [innerSum, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

lemma block_Phi {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    (φ : κ → (QV p μ →ₗ[ZMod p] QV p ν)) (u : QV p (κ × μ)) (i : κ) :
    block (PhiMap φ u) i = φ i (block u i) := by
  funext t
  simp [PhiMap, block, blockMap]
  rfl

lemma block_add {κ μ : Type*} (v w : QV p (κ × μ)) (i : κ) :
    block (v + w) i = block v i + block w i := rfl

/-- An isotropic subspace supported on the blocks `S` has dimension at most `|S| |K|`. -/
lemma finrank_supported_le [Fact p.Prime] {n : ℕ} {K : Type*} [Fintype K]
    (Lb : Submodule (ZMod p) (QV p (Fin n × K))) (hLb : IsIsotropic Lb) (S : Finset (Fin n))
    (W : Submodule (ZMod p) (QV p (Fin n × K))) (hWL : W ≤ Lb)
    (hWS : ∀ v ∈ W, ∀ u ∉ S, ∀ κ, v (u, κ) = 0) :
    Module.finrank (ZMod p) W ≤ S.card * Fintype.card K := by
  classical
  let r : QV p (Fin n × K) →ₗ[ZMod p] QV p (S × K) :=
    LinearMap.funLeft (ZMod p) (ZMod p × ZMod p) (fun uκ : S × K => (uκ.1.1, uκ.2))
  have hr : ∀ v uκ, r v uκ = v (uκ.1.1, uκ.2) := fun _ _ => rfl
  have hsymp : ∀ v ∈ W, ∀ w ∈ W, symp (r v) (r w) = symp v w := by
    intro v hv w hw
    rw [symp_apply, symp_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [hr]
    rw [Finset.sum_coe_sort S (fun u => ∑ κ, ((v (u, κ)).1 * (w (u, κ)).2 -
      (v (u, κ)).2 * (w (u, κ)).1))]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro u _ hu
    apply Finset.sum_eq_zero
    intro κ _
    rw [hWS v hv u hu κ]
    simp
  have hinj : Function.Injective (r.comp W.subtype) := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    apply Subtype.ext
    funext uκ
    obtain ⟨u, κ⟩ := uκ
    by_cases hu : u ∈ S
    · have := congrFun h (⟨u, hu⟩, κ)
      simpa [hr] using this
    · show v (u, κ) = w (u, κ)
      rw [hWS v hv u hu κ, hWS w hw u hu κ]
  have hiso : IsIsotropic (LinearMap.range (r.comp W.subtype)) := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    rw [mem_sympPerp]
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    rw [hsymp w hw v hv]
    exact (mem_sympPerp _ _).mp (hLb (hWL hv)) w (hWL hw)
  have h1 := finrank_le_of_isotropic _ hiso
  rw [LinearMap.finrank_range_of_inj hinj] at h1
  simpa [Fintype.card_prod, Fintype.card_coe] using h1

end P57

/-- Proposition 5.7 (arXiv:2610.02648v1, p. 23), with the boundary condition `s ≤ n`: let
`L̃_AEL = Φ(L_base) ⊕ L_0^{⊕n}` be the AEL code over a `∆`-regular bipartite graph with the expander
mixing property for `λ`, `q = p^b`, and assume `L_0` is pure: every nonzero `h ∈ L_0^{⊥sym}` has
`wt_q(h) ≥ α∆`, `α ∈ (0,1)`. For `0 ≤ τ < α`, `β(τ) = λ²τ/(α−τ)²` and `s = ⌊β(τ)n⌋ ≤ n`,
`A_{≤τn}(L_AEL) ≤ C(n,s) q^{ks} |L_0|^s = C(n,s) q^{∆s}`. -/
theorem solution {p : ℕ} [Fact p.Prime] {n Δ k b : ℕ} (hb : 1 ≤ b)
    (nbr : Fin n × Fin Δ → Fin n) (hreg : RandQLDPCGV.IsRightRegular nbr) (lam : ℝ) (hmix : HasMixing nbr lam)
    (Lbase : Submodule (ZMod p) (QV p (Fin n × (Fin k × Fin b)))) (hbase : IsIsotropic Lbase)
    (L0 : Submodule (ZMod p) (QV p (Fin Δ × Fin b)))
    (φ : Fin n → (QV p (Fin k × Fin b) →ₗ[ZMod p] QV p (Fin Δ × Fin b)))
    (hφ : ∀ u, IsInnerEncoding L0 (φ u))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hpure : ∀ h ∈ sympPerp L0, h ≠ 0 → α * Δ ≤ (wtBlk h : ℝ))
    (τ : ℝ) (hτ : 0 ≤ τ) (hτα : τ < α) (hs : ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ ≤ n) :
    (aelCountLe nbr Lbase L0 φ τ : ℝ) ≤
        ((n.choose ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ : ℕ) : ℝ) *
          ((p : ℝ) ^ b) ^ (k * ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊) *
          (Nat.card L0 : ℝ) ^ ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ ∧
      ((n.choose ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ : ℕ) : ℝ) *
          ((p : ℝ) ^ b) ^ (k * ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊) *
          (Nat.card L0 : ℝ) ^ ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ =
        ((n.choose ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ : ℕ) : ℝ) *
          ((p : ℝ) ^ b) ^ (Δ * ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set s := ⌊lam ^ 2 * τ / (α - τ) ^ 2 * n⌋₊ with hsdef
  -- Step A: the left support of a low-weight codeword has at most `s` vertices
  have hstepA : ∀ f ∈ aelTilde Lbase L0 φ, ((rightSupp nbr (edgeLabel f)).card : ℝ) ≤ τ * n →
      (leftSupp (edgeLabel f)).card ≤ s := by
    intro f hf hV
    have hblock : ∀ u, block f u ∈ sympPerp L0 := by
      intro u
      obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨y, -, rfl⟩ := Submodule.mem_map.mp hx
      rw [P57.block_add, P57.block_Phi]
      exact Submodule.add_mem _ ((hφ u).1 ((P57.mem_innerSum _ a).mp ha u)) ((hφ u).2.2.2.1 _)
    have hU : ∀ u, (∃ j, edgeLabel f (u, j) ≠ 0) → α * Δ ≤ (leftViewWt (edgeLabel f) u : ℝ) := by
      rintro u ⟨j, hj⟩
      have hne : block f u ≠ 0 := by
        intro h0
        apply hj
        funext ℓ
        have := congrFun h0 (j, ℓ)
        simpa [edgeLabel, block] using this
      have h1 := hpure _ (hblock u) hne
      have heq : wtBlk (block f u) = leftViewWt (edgeLabel f) u := by
        unfold wtBlk blockSupp leftViewWt
        congr 1
      rw [← heq]
      exact h1
    have h56 := lemma_5_6 nbr hreg lam hmix τ α hτ hτα hα1.le (edgeLabel f) hV hU
    exact Nat.le_floor h56
  -- the finsets
  set F : Finset (QV p (Fin n × (Fin Δ × Fin b))) := Finset.univ.filter fun f =>
    f ∈ aelTilde Lbase L0 φ ∧ ((rightSupp nbr (edgeLabel f)).card : ℝ) ≤ τ * n with hFdef
  have hF : aelCountLe nbr Lbase L0 φ τ = F.card := by
    unfold aelCountLe
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [hFdef]
  set G : Finset (Fin n) → Finset (QV p (Fin n × (Fin Δ × Fin b))) := fun S =>
    Finset.univ.filter fun f => f ∈ aelTilde Lbase L0 φ ∧ leftSupp (edgeLabel f) ⊆ S with hGdef
  have hFG : F ⊆ (Finset.univ.powersetCard s).biUnion G := by
    intro f hf
    simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hA := hstepA f hf.1 hf.2
    obtain ⟨S, hS1, -, hS2⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hA
      (by simpa using hs)
    rw [Finset.mem_biUnion]
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS2⟩, by simp [hGdef, hf.1, hS1]⟩
  -- Step C: codewords supported on `S`
  have hGS : ∀ S : Finset (Fin n), (G S).card ≤
      p ^ (S.card * (k * b)) * (Fintype.card L0) ^ S.card := by
    intro S
    set W : Submodule (ZMod p) (QV p (Fin n × (Fin k × Fin b))) :=
      Lbase ⊓ ⨅ u ∈ Sᶜ, LinearMap.ker (blockMap (p := p) (μ := Fin k × Fin b) u) with hWdef
    have hmemW : ∀ x, x ∈ W ↔ x ∈ Lbase ∧ ∀ u ∉ S, block x u = 0 := by
      intro x
      simp only [hWdef, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
        Finset.mem_compl]
      rfl
    set XS : Finset (QV p (Fin n × (Fin k × Fin b))) := Finset.univ.filter (· ∈ W) with hXS
    set AS : Finset (QV p (Fin n × (Fin Δ × Fin b))) := Finset.univ.filter fun a =>
      a ∈ innerSum (fun _ : Fin n => L0) ∧ ∀ u ∉ S, block a u = 0 with hAS
    have hsub : G S ⊆ (XS ×ˢ AS).image (fun xa => xa.2 + PhiMap φ xa.1) := by
      intro f hf
      simp only [hGdef, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨hf1, hf2⟩ := hf
      obtain ⟨a, ha, x', hx', hfa⟩ := Submodule.mem_sup.mp hf1
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hx'
      have hzero : ∀ u ∉ S, block f u = 0 := by
        intro u hu
        funext jℓ
        obtain ⟨j, ℓ⟩ := jℓ
        by_contra hne
        apply hu
        apply hf2
        simp only [leftSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨j, fun h0 => hne ?_⟩
        have := congrFun h0 ℓ
        simpa [edgeLabel, block] using this
      have hxz : ∀ u ∉ S, block x u = 0 ∧ block a u = 0 := by
        intro u hu
        have h1 : block a u + φ u (block x u) = 0 := by
          rw [← P57.block_Phi, ← P57.block_add, hfa]
          exact hzero u hu
        have h2 : φ u (block x u) ∈ L0 := by
          have : φ u (block x u) = -block a u := eq_neg_of_add_eq_zero_right h1
          rw [this]
          exact L0.neg_mem ((P57.mem_innerSum _ a).mp ha u)
        have h3 := (hφ u).2.2.2.2 _ h2
        refine ⟨h3, ?_⟩
        rw [h3, map_zero, add_zero] at h1
        exact h1
      rw [Finset.mem_image]
      refine ⟨(x, a), ?_, ?_⟩
      · simp only [Finset.mem_product, hXS, hAS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hmemW x).mpr ⟨hx, fun u hu => (hxz u hu).1⟩, ha, fun u hu => (hxz u hu).2⟩
      · exact hfa
    have hX : XS.card ≤ p ^ (S.card * (k * b)) := by
      have h1 : XS.card = Fintype.card W := by
        rw [hXS, Fintype.card_subtype]
      have h2 : Fintype.card W = p ^ Module.finrank (ZMod p) W := by
        rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card p]
      have h3 : Module.finrank (ZMod p) W ≤ S.card * (k * b) := by
        have := P57.finrank_supported_le Lbase hbase S W inf_le_left (fun v hv u hu κ => by
          have := ((hmemW v).mp hv).2 u hu
          exact congrFun this κ)
        simpa [Fintype.card_prod] using this
      rw [h1, h2]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos h3
    have hA : AS.card ≤ (Fintype.card L0) ^ S.card := by
      let g : QV p (Fin n × (Fin Δ × Fin b)) → (S → L0) := fun a u =>
        if h : block a u.1 ∈ L0 then ⟨block a u.1, h⟩ else 0
      have hinj : Set.InjOn g AS := by
        intro a ha a' ha' hgg
        simp only [hAS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha ha'
        funext uj
        obtain ⟨u, j⟩ := uj
        by_cases hu : u ∈ S
        · have h1 := congrFun hgg ⟨u, hu⟩
          have hm := (P57.mem_innerSum _ a).mp ha.1 u
          have hm' := (P57.mem_innerSum _ a').mp ha'.1 u
          simp only [g, hm, hm', dif_pos] at h1
          have h2 := congrArg Subtype.val h1
          exact congrFun h2 j
        · have h1 := congrFun (ha.2 u hu) j
          have h2 := congrFun (ha'.2 u hu) j
          simp only [block, Pi.zero_apply] at h1 h2
          rw [h1, h2]
      calc AS.card ≤ (Finset.univ : Finset (S → L0)).card :=
            Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
        _ = (Fintype.card L0) ^ S.card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    calc (G S).card ≤ ((XS ×ˢ AS).image (fun xa => xa.2 + PhiMap φ xa.1)).card :=
          Finset.card_le_card hsub
      _ ≤ (XS ×ˢ AS).card := Finset.card_image_le
      _ = XS.card * AS.card := Finset.card_product _ _
      _ ≤ p ^ (S.card * (k * b)) * (Fintype.card L0) ^ S.card := Nat.mul_le_mul hX hA
  -- Step D: the union bound
  have hcount : F.card ≤ n.choose s * (p ^ (s * (k * b)) * Fintype.card L0 ^ s) := by
    calc F.card ≤ ((Finset.univ.powersetCard s).biUnion G).card := Finset.card_le_card hFG
      _ ≤ ∑ S ∈ Finset.univ.powersetCard s, (G S).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            p ^ (s * (k * b)) * Fintype.card L0 ^ s := by
          apply Finset.sum_le_sum
          intro S hS
          have hcard := (Finset.mem_powersetCard.mp hS).2
          rw [← hcard]
          exact hGS S
      _ = n.choose s * (p ^ (s * (k * b)) * Fintype.card L0 ^ s) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hNat : (Nat.card L0 : ℝ) = (Fintype.card L0 : ℝ) := by
    rw [Nat.card_eq_fintype_card]
  refine ⟨?_, ?_⟩
  · rw [hF, hNat]
    have h1 : (F.card : ℝ) ≤ ((n.choose s * (p ^ (s * (k * b)) * Fintype.card L0 ^ s) : ℕ) : ℝ) := by
      exact_mod_cast hcount
    refine h1.trans (le_of_eq ?_)
    push_cast
    rw [← pow_mul, show b * (k * s) = s * (k * b) by ring]
    ring
  · -- `q^{ks} |L_0|^s = q^{∆ s}`
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have hs0 : s = 0 := by
        rw [hsdef]
        subst hn
        simp
      rw [hs0]
      simp
    · have hdim := (hφ ⟨0, hn⟩).2.1
      simp only [Fintype.card_prod, Fintype.card_fin] at hdim
      have hcardL0 : (Nat.card L0 : ℝ) = (p : ℝ) ^ Module.finrank (ZMod p) L0 := by
        rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card p]
        push_cast
        ring
      rw [hcardL0, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
      congr 2
      have : Module.finrank (ZMod p) L0 = Δ * b - k * b := by omega
      rw [this]
      have hkb : k * b ≤ Δ * b := by omega
      zify [hkb]
      ring
