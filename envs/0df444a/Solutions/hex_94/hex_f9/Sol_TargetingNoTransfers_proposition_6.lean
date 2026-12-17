-- Prove2me | solution 1 for TargetingNoTransfers.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:24:18.186661+00:00
-- url     : https://prove2.me/submissions/d68ae698-2a58-4c4a-8cfd-6210f30e4864

import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace

open TargetingNoTransfers Set
private abbrev V (N : ℕ) := Fin N → ℝ
private def mass {N} (x : V N) := ∑ i, x i
private noncomputable def normPt {N} (x : V N) := mk (fun i => x i / mass x)
private noncomputable def W {N} (u : Pt N → ℝ) (x : V N) := mass x * u (normPt x)

private lemma mass_nonneg {N} {x : V N} (hx : 0 ≤ x) : 0 ≤ mass x :=
  Finset.sum_nonneg (fun i _ => hx i)

private lemma mass_eq_zero {N} {x : V N} (hx : 0 ≤ x) (h : mass x = 0) : x = 0 := by
  funext i
  apply le_antisymm _ (hx i)
  exact (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)).trans_eq h

private lemma normalSimplex {N} {x : V N} (hx : 0 ≤ x) (h : 0 < mass x) :
    normPt x ∈ simplex N := by
  refine ⟨fun i => div_nonneg (hx i) h.le, ?_⟩
  change ∑ i, x i / mass x = 1
  rw [← Finset.sum_div, ← mass, div_self h.ne']

private lemma w_on {N} (u : Pt N → ℝ) (x : Pt N) (hx : x ∈ simplex N) :
    W u x.ofLp = u x := by
  have hm : mass x.ofLp = 1 := hx.2
  have eqv : normPt x.ofLp = x := by ext i; change x i / mass x.ofLp = x i; rw [hm,div_one]
  rw [W,hm,one_mul,eqv]

private lemma w_smul {N} (u : Pt N → ℝ) (x : V N) (a : ℝ) :
    W u (a • x) = a * W u x := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [W,mass]
  have hm : mass (a • x) = a * mass x := by simp [mass,Finset.mul_sum]
  have hn : normPt (a • x) = normPt x := by
    ext i
    change a*x i / mass (a • x) = x i / mass x
    rw [hm,mul_div_mul_left _ _ ha]
  rw [W,hm,hn,W,mul_assoc]

private lemma w_add {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u)
    (x y : V N) (hx : 0 ≤ x) (hy : 0 ≤ y) : W u (x+y) ≤ W u x + W u y := by
  rcases (mass_nonneg hx).eq_or_lt with h|h
  · have := mass_eq_zero hx h.symm; subst x; simp [W,mass]
  rcases (mass_nonneg hy).eq_or_lt with k|k
  · have := mass_eq_zero hy k.symm; subst y; simp [W,mass]
  have hh := add_pos h k
  have hm : mass (x+y) = mass x + mass y := Finset.sum_add_distrib
  let a := mass x / (mass x + mass y)
  let b := mass y / (mass x + mass y)
  have hab : a+b=1 := by dsimp [a,b]; rw [← add_div,div_self hh.ne']
  have hc := hu.2 (normalSimplex hx h) (normalSimplex hy k)
    (div_nonneg h.le hh.le) (div_nonneg k.le hh.le) hab
  have he : a • normPt x + b • normPt y = normPt (x+y) := by
    ext i
    change a*(x i / mass x) + b*(y i / mass y) = (x i+y i) / mass (x+y)
    rw [hm]; dsimp [a,b]; field_simp <;> ring
  change u (a • normPt x + b • normPt y) ≤ a*u (normPt x)+b*u (normPt y) at hc
  rw [he] at hc
  simp only [W,hm]
  calc
    _ ≤ (mass x + mass y)*(a*u (normPt x)+b*u (normPt y)) := mul_le_mul_of_nonneg_left hc hh.le
    _ = _ := by dsimp [a,b]; field_simp <;> ring

private lemma w_convex {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u) :
    ConvexOn ℝ (Ici (0 : V N)) (W u) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb _
  simpa only [w_smul,smul_eq_mul] using w_add hu (a • x) (b • y)
    (smul_nonneg ha hx) (smul_nonneg hb hy)

private def corner {N} (y : V N) (s : Finset (Fin N)) : V N :=
  fun i => if i ∈ s then y i else 0

private noncomputable def hull {N} (u : Pt N → ℝ) (y : V N) :=
  ⨆ s : Finset (Fin N), W u (corner y s)

private lemma under_hull {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u)
    {x y : V N} (hx : 0 ≤ x) (hxy : x ≤ y) : W u x ≤ hull u y := by
  classical
  let v := univ.pi (fun i : Fin N => ({0,y i} : Set ℝ))
  have hin : x ∈ convexHull ℝ v := by
    rw [show v = _ from rfl, convexHull_pi]
    intro i _
    change x i ∈ convexHull ℝ {0,y i}
    rw [convexHull_pair,segment_eq_Icc (show (0 : ℝ) ≤ y i from (hx i).trans (hxy i))]
    exact ⟨hx i,hxy i⟩
  have hv {z : V N} (hz : z ∈ v) (i) : z i = 0 ∨ z i = y i := hz i trivial
  obtain ⟨z,hz,hxz⟩ := (w_convex hu).exists_ge_of_mem_convexHull (t := v)
    (fun z hz i => (hv hz i).elim (fun h => h.ge) (fun h => h ▸ (hx i).trans (hxy i))) hin
  let s := Finset.univ.filter (fun i => z i = y i)
  have he : z = corner y s := by
    funext i
    by_cases h : z i = y i
    · simp [corner,s,h]
    · simpa [corner,s,h] using (hv hz i).resolve_right h
  rw [he] at hxz
  exact hxz.trans (le_ciSup (Finite.bddAbove_range (fun t => W u (corner y t))) s)

private lemma corner_le {N} {x : V N} (hx : 0 ≤ x) (s : Finset (Fin N)) :
    0 ≤ corner x s ∧ corner x s ≤ x := by
  constructor
  · intro i; change 0 ≤ ite _ _ _; split <;> first | exact hx i | exact le_rfl
  · intro i; change ite _ _ _ ≤ x i; split <;> first | exact hx i | exact le_rfl

private lemma hull_mono {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u)
    {x y : V N} (hx : 0 ≤ x) (hxy : x ≤ y) : hull u x ≤ hull u y :=
  ciSup_le fun s => under_hull hu (corner_le hx s).1 ((corner_le hx s).2.trans hxy)

private lemma hull_scale {N} (u : Pt N → ℝ) (y : V N) {a : ℝ} (ha : 0 ≤ a) :
    hull u (a • y) = a * hull u y := by
  have hc (s : Finset (Fin N)) : corner (a • y) s = a • corner y s := by
    ext i; by_cases h : i ∈ s <;> simp [corner,h]
  simp only [hull,hc,w_smul]
  rw [Real.mul_iSup_of_nonneg ha]

private lemma hull_add {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u)
    {x y : V N} (hx : 0 ≤ x) (hy : 0 ≤ y) : hull u (x+y) ≤ hull u x + hull u y := by
  apply ciSup_le; intro s
  have e : corner (x+y) s = corner x s + corner y s := by
    ext i; by_cases h : i ∈ s <;> simp [corner,h]
  rw [e]
  exact (w_add hu _ _ (corner_le hx s).1 (corner_le hy s).1).trans (add_le_add
    (le_ciSup (Finite.bddAbove_range (fun t => W u (corner x t))) s) (le_ciSup (Finite.bddAbove_range (fun t => W u (corner y t))) s))

private def posv {N} (y : V N) : V N := fun i => max (y i) 0

private lemma corner_bound {N : ℕ} [Nonempty (Fin N)] {u : Pt N → ℝ} (hu : ∀ θ ∈ simplex N, 0 ≤ u θ)
    {δ : ℝ} (hd : 0 ≤ δ) (hap : ∀ i, ∀ p ∈ Rset i, Bop i u p ≤ δ)
    {θ : Pt N} (hθ : θ ∈ simplex N) (s : Finset (Fin N)) :
    W u (corner θ.ofLp s) ≤ u θ + (N:ℝ)*δ := by
  classical
  let z := corner θ.ofLp s
  have ⟨hz,hzθ⟩ := corner_le (show 0 ≤ θ.ofLp from hθ.1) s
  rcases (mass_nonneg hz).eq_or_lt with hm|hm
  · change mass z * _ ≤ _
    rw [← hm,zero_mul]
    exact add_nonneg (hu θ hθ) (by positivity)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image z Finset.univ_nonempty
  have hsum : mass z ≤ (N:ℝ)*z i := by
    simpa [mass] using Finset.sum_le_sum (fun j (hj : j ∈ Finset.univ) => hi j hj)
  have hzi : 0 < z i := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N) hn
    linarith only [this,hsum,hm]
  have his : i ∈ s := by by_contra h; simp [z,corner,h] at hzi
  have hei : z i = θ i := by simp [z,corner,his]
  have hrel : (θ,normPt z) ∈ Rset i := by
    refine ⟨hθ,normalSimplex hz hm,?_⟩
    intro j _
    change z j / mass z * θ i ≤ θ j * (z i / mass z)
    rw [hei,div_mul_eq_mul_div,mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hzθ j) (hθ.1 i)) hm.le
  have h := hap i _ hrel
  change θ i*u (normPt z) - (z i/mass z)*u θ ≤ δ at h
  rw [← hei] at h
  change 0 < mass z at hm
  have h' := mul_le_mul_of_nonneg_left h hm.le
  have he := div_mul_cancel₀ (z i) hm.ne'
  change mass z * u (normPt z) ≤ _
  apply le_of_mul_le_mul_left (a := z i) _ hzi
  linear_combination h' + mul_le_mul_of_nonneg_right hsum hd + (u θ)*he


private lemma exact_B {N} {u : Pt N → ℝ} (hu : ∀ θ ∈ simplex N, 0 ≤ u θ)
    (hr : CondR u) (i : Fin N) (p : Pt N × Pt N) (hp : p ∈ Rset i) : Bop i u p ≤ 0 := by
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hy,hrel⟩ := hp
  change x i*u y-y i*u x ≤ 0
  rcases (hx.1 i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul]; linarith [mul_nonneg (hy.1 i) (hu x hx)]
  rcases (hy.1 i).eq_or_lt with hj|hj
  · have hy0 (k) : y k = 0 := by
      rcases eq_or_ne k i with rfl|hn
      · exact hj.symm
      have hk := hrel k hn
      change y k*x i ≤ x k*y i at hk
      rw [← hj,mul_zero] at hk
      exact le_antisymm (nonpos_of_mul_nonpos_left hk hi) (hy.1 k)
    have hh := hy.2; simp [hy0] at hh
  have hc := hr i y hy x hx ⟨hj,hi,fun k hk => (div_le_div_iff₀ hj hi).2 (hrel k hk)⟩
  linarith [(div_le_div_iff₀ hj hi).1 hc]

private lemma simplex_conv {N} : Convex ℝ (simplex N) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp [PiLp.add_apply,PiLp.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,hx.2,hy.2,hab]

private lemma dot_mix {N} (a b : ℝ) (x y z : Pt N) :
    dot (a • x+b • y) z = a*dot x z + b*dot y z := by
  simp [dot,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

private lemma implement_forward {N} {u : Pt N → ℝ} {x : Pt N → Pt N}
    (hx : IsAllocation x) (hic : IsIC x) (he : ∀ θ ∈ simplex N, u θ = dot θ (x θ)) :
    ConvexOn ℝ (simplex N) u ∧ CondR u := by
  constructor
  · refine ⟨simplex_conv,?_⟩
    intro y hy z hz a b ha hb hab
    have ht := simplex_conv hy hz ha hb hab
    rw [he _ ht,he y hy,he z hz,dot_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (hic y hy _ ht) ha)
      (mul_le_mul_of_nonneg_left (hic z hz _ ht) hb)
  · intro i y hy z hz hr
    rw [he y hy,he z hz]
    calc
      dot y (x y)/y i ≤ dot z (x y)/z i := by
        simp only [dot,Finset.sum_div]
        apply Finset.sum_le_sum; intro k _
        rw [mul_div_right_comm,mul_div_right_comm]
        apply mul_le_mul_of_nonneg_right _ (hx y hy k)
        rcases eq_or_ne k i with rfl|hn
        · simp [hr.1.ne',hr.2.1.ne']
        exact hr.2.2 k hn
      _ ≤ _ := div_le_div_of_nonneg_right (hic z hz y hy) hr.2.1.le

private lemma linear_support {N : ℕ} [Nonempty (Fin N)] {u : Pt N → ℝ}
    (hu : ∀ θ ∈ simplex N, 0 ≤ u θ) (hc : ConvexOn ℝ (simplex N) u) (hr : CondR u)
    (θ : Pt N) (ht : θ ∈ simplex N) :
    ∃ v : Pt N, (∀ i, 0 ≤ v i) ∧ dot θ v = u θ ∧ ∀ y ∈ simplex N, dot y v ≤ u y := by
  classical
  let Q (x : V N) := hull u (posv x)
  have eQ {x : Pt N} (hx : x ∈ simplex N) : Q x.ofLp = u x := by
    have hp : posv x.ofLp = x.ofLp := funext fun i => max_eq_left (hx.1 i)
    change hull u (posv x.ofLp) = u x
    rw [hp]; apply le_antisymm
    · apply ciSup_le; intro s
      simpa using corner_bound hu le_rfl (exact_B hu hr) hx s
    · rw [← w_on u x hx]; exact under_hull hc hx.1 le_rfl
  have hQ0 (x : V N) : 0 ≤ Q x := by
    have h0 : W u 0 = 0 := by simp [W,mass]
    rw [← h0]
    exact under_hull hc le_rfl (fun i => le_max_right _ _)
  have hsm (c : ℝ) (hp : 0 < c) (x : V N) : Q (c • x) = c * Q x := by
    have e : posv (c • x) = c • posv x := by
      ext i; change max (c*x i) 0 = c*max (x i) 0
      rw [mul_max_of_nonneg _ _ hp.le,mul_zero]
    change hull u (posv (c • x)) = _
    rw [e,hull_scale u _ hp.le]
  have hadd (x y : V N) : Q (x+y) ≤ Q x+Q y :=
    (hull_mono hc (fun i => le_max_right _ _) (show posv (x+y) ≤ posv x + posv y from
      fun i => max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _)))).trans
      (hull_add hc (fun i => le_max_right _ _) (fun i => le_max_right _ _))
  have ht0 : θ.ofLp ≠ 0 := by
    intro h; have hm : mass θ.ofLp = 1 := ht.2; simp [h,mass] at hm
  let f : V N →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton θ.ofLp (u θ) ht0
  obtain ⟨L,he,hL⟩ := exists_extension_of_le_sublinear f Q hsm hadd (by
    rintro ⟨x,hx⟩; obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearPMap.mkSpanSingleton'_apply]; change c*u θ ≤ _
    rcases le_or_gt c 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (hu θ ht)).trans (hQ0 _)
    · rw [hsm c h,eQ ht])
  have hself : L θ.ofLp = u θ := by
    rw [← f.domain.coe_mk θ.ofLp (Submodule.mem_span_singleton_self _),he]
    exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
  let v := mk (fun i => L (Pi.single i 1))
  have repr (y : Pt N) : dot y v = L y.ofLp := by
    change ∑ i, y i * L (Pi.single i 1) = L y.ofLp
    simp_rw [← smul_eq_mul,← L.map_smul,← map_sum]
    congr 1; ext i
    simp [Pi.single_apply,mul_ite]
  refine ⟨v,?_,(repr _).trans hself,fun y hy => (repr _).le.trans ((hL _).trans_eq (eQ hy))⟩
  intro i
  have h := hL (-Pi.single i 1)
  have hz : posv (-Pi.single i 1 : V N) = 0 := by
    ext j; by_cases hej : j=i <;> simp [posv,Pi.single_apply,hej]
  have hez (s : Finset (Fin N)) : corner (0 : V N) s = 0 := by ext j; simp [corner]
  simp [Q,hz,hull,hez,W,mass] at h
  exact h

theorem solution {N : ℕ} (hN : 2 ≤ N) (U : Pt N → ℝ) (hU : ∀ θ ∈ simplex N, 0 ≤ U θ) :
    (∃ x : Pt N → Pt N, IsAllocation x ∧ IsIC x ∧ ∀ θ ∈ simplex N, U θ = dot θ (x θ)) ↔
      ConvexOn ℝ (simplex N) U ∧ CondR U := by
  classical
  constructor
  · rintro ⟨x,hx,hi,he⟩; exact implement_forward hx hi he
  · rintro ⟨hc,hr⟩
    letI : NeZero N := ⟨by omega⟩
    choose v hv using (fun θ : simplex N => linear_support hU hc hr θ.1 θ.2)
    let x (θ : Pt N) := if ht : θ ∈ simplex N then v ⟨θ,ht⟩ else 0
    have he θ (ht : θ ∈ simplex N) : x θ = v ⟨θ,ht⟩ := dif_pos ht
    refine ⟨x,fun θ ht i => he θ ht ▸ (hv ⟨θ,ht⟩).1 i,?_,fun θ ht => he θ ht ▸ (hv ⟨θ,ht⟩).2.1.symm⟩
    intro θ ht y hy
    rw [he θ ht,he y hy,(hv ⟨θ,ht⟩).2.1]
    exact (hv ⟨y,hy⟩).2.2 θ ht
