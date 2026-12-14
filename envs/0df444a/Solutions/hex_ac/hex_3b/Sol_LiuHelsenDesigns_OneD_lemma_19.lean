-- Prove2me | solution 1 for LiuHelsenDesigns.OneD.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:10:36.770927+00:00
-- url     : https://prove2.me/submissions/5ccecf28-e7ef-4f8a-ad48-4537a83bf25d

import Definitions.hex_9e.hex_db.Def_LiuHelsenDesigns_OneD_elementary

open LiuHelsenDesigns.OneD

namespace P2M_ac3bc93b

/-- Abbreviation for the total register space. -/
abbrev V (a b c : ℕ) := Register a × (Register b × Register c)

/-- `onAB` as a linear equivalence. -/
noncomputable def onABL {a b c : ℕ}
    (P : (Register a × Register b) ≃ₗ[ZMod 2] (Register a × Register b)) :
    V a b c ≃ₗ[ZMod 2] V a b c :=
  ((LinearEquiv.prodAssoc (ZMod 2) (Register a) (Register b) (Register c)).symm.trans
    (P.prodCongr (LinearEquiv.refl (ZMod 2) (Register c)))).trans
    (LinearEquiv.prodAssoc (ZMod 2) (Register a) (Register b) (Register c))

lemma onABL_apply {a b c : ℕ}
    (P : (Register a × Register b) ≃ₗ[ZMod 2] (Register a × Register b)) (v : V a b c) :
    onABL P v = onAB P v := rfl

lemma step2 {a b c : ℕ} (N : V a b c ≃ₗ[ZMod 2] V a b c)
    (hi : ∀ x : Register a, (N (x, 0, 0)).2.2 = 0)
    (hii : ∀ z : Register c, ∃ w : Register b × Register c, N (0, w) = (0, 0, z)) :
    ∃ P : (Register a × Register b) ≃ₗ[ZMod 2] (Register a × Register b),
    ∃ R : (Register b × Register c) ≃ₗ[ZMod 2] (Register b × Register c),
      ∀ u, N u = onAB P (onBC R u) := by
  have hi' : ∀ x : Register a, (N (x, 0)).2.2 = 0 := fun x => hi x
  -- the two blocks of `N`, projected to `A ⊕ B`
  let πAB : V a b c →ₗ[ZMod 2] Register a × Register b :=
    LinearMap.prod (LinearMap.fst _ _ _) ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  let fA : Register a →ₗ[ZMod 2] Register a × Register b :=
    πAB.comp ((N : V a b c →ₗ[ZMod 2] V a b c).comp (LinearMap.inl _ _ _))
  let fBC : (Register b × Register c) →ₗ[ZMod 2] Register a × Register b :=
    πAB.comp ((N : V a b c →ₗ[ZMod 2] V a b c).comp (LinearMap.inr _ _ _))
  have hfA : ∀ x, fA x = ((N (x, 0)).1, (N (x, 0)).2.1) := fun x => rfl
  have hfBC : ∀ w, fBC w = ((N (0, w)).1, (N (0, w)).2.1) := fun w => rfl
  have hsplit : ∀ x w, N (x, w) = N (x, 0) + N (0, w) := by
    intro x w
    rw [← map_add]
    simp
  have hinj : Function.Injective fA := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hfA] at hx
    have h1 : N (x, 0) = 0 := by
      have e1 : (N (x, 0)).1 = 0 := congrArg Prod.fst hx
      have e2 : (N (x, 0)).2.1 = 0 := congrArg Prod.snd hx
      have e3 : (N (x, 0)).2.2 = 0 := hi' x
      exact Prod.ext e1 (Prod.ext e2 e3)
    have h2 : ((x, 0) : V a b c) = 0 := N.injective (by rw [h1, map_zero])
    exact congrArg Prod.fst h2
  have hdisj : Disjoint (LinearMap.range fA) (LinearMap.range fBC) := by
    rw [Submodule.disjoint_def]
    rintro s ⟨x, rfl⟩ ⟨w, hw⟩
    obtain ⟨w', hw'⟩ := hii (-(N (0, w)).2.2)
    have h3 : N (x, 0) = N (0, w + w') := by
      rw [show ((0 : Register a), w + w') = (0, w) + (0, w') by simp, map_add, hw']
      rw [hfA, hfBC] at hw
      simp only [Prod.mk.injEq] at hw
      obtain ⟨e1, e2⟩ := hw
      symm at e1 e2
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [e1]
      · simp [e2]
      · simp [hi' x]
    have h4 : ((x, 0) : V a b c) = (0, w + w') := N.injective h3
    have h5 : x = 0 := congrArg Prod.fst h4
    rw [h5, map_zero]
  have hcodisj : Codisjoint (LinearMap.range fA) (LinearMap.range fBC) := by
    rw [codisjoint_iff, eq_top_iff]
    intro s _
    set v := N.symm (s.1, s.2, 0) with hv
    have hNv : N v = (s.1, s.2, 0) := N.apply_symm_apply _
    have hs : s = fA v.1 + fBC v.2 := by
      have h6 : N v = N (v.1, 0) + N (0, v.2) := hsplit v.1 v.2
      rw [hfA, hfBC]
      rw [hNv] at h6
      refine Prod.ext ?_ ?_
      · have := congrArg Prod.fst h6
        simpa using this
      · have := congrArg (fun t => t.2.1) h6
        simpa using this
    rw [hs]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  have hcompl : IsCompl (LinearMap.range fA) (LinearMap.range fBC) := ⟨hdisj, hcodisj⟩
  let ψ := LinearEquiv.ofInjective fA hinj
  have hrkA : Module.finrank (ZMod 2) (LinearMap.range fA) = a := by
    rw [← ψ.finrank_eq]
    simp
  have hrkB : Module.finrank (ZMod 2) (LinearMap.range fBC) = b := by
    have := Submodule.finrank_add_eq_of_isCompl hcompl
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at this
    omega
  let eB : Register b ≃ₗ[ZMod 2] LinearMap.range fBC :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hrkB])
  let P : (Register a × Register b) ≃ₗ[ZMod 2] (Register a × Register b) :=
    (ψ.prodCongr eB).trans (Submodule.prodEquivOfIsCompl _ _ hcompl)
  have hP : ∀ x y, P (x, y) = fA x + (eB y : Register a × Register b) := fun x y => rfl
  have hPsymm : ∀ w, P.symm (fBC w) = (0, eB.symm ⟨fBC w, LinearMap.mem_range_self _ _⟩) := by
    intro w
    apply P.injective
    rw [P.apply_symm_apply, hP, map_zero, zero_add, LinearEquiv.apply_symm_apply]
  let Rl : (Register b × Register c) →ₗ[ZMod 2] (Register b × Register c) :=
    LinearMap.prod ((LinearMap.snd (ZMod 2) (Register a) (Register b)).comp
        (P.symm.toLinearMap.comp fBC))
      ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp
        ((N : V a b c →ₗ[ZMod 2] V a b c).comp (LinearMap.inr _ _ _))))
  have hRl : ∀ w, Rl w = ((P.symm (fBC w)).2, (N (0, w)).2.2) := fun w => rfl
  have hRinj : Function.Injective Rl := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [hRl] at hw
    have h1 : (P.symm (fBC w)).2 = 0 := congrArg Prod.fst hw
    have h2 : (N (0, w)).2.2 = 0 := congrArg Prod.snd hw
    have h3 : fBC w = 0 := by
      rw [hPsymm] at h1
      have h7 : (⟨fBC w, LinearMap.mem_range_self _ _⟩ : LinearMap.range fBC) = 0 := by
        have := congrArg eB h1
        rwa [LinearEquiv.apply_symm_apply, map_zero] at this
      exact congrArg Subtype.val h7
    have h4 : N (0, w) = 0 := by
      rw [hfBC] at h3
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h3
      exact Prod.ext h3.1 (Prod.ext h3.2 h2)
    have h5 : ((0, w) : V a b c) = 0 := N.injective (by rw [h4, map_zero])
    exact congrArg Prod.snd h5
  let R := LinearEquiv.ofInjectiveEndo Rl hRinj
  refine ⟨P, R, fun u => ?_⟩
  obtain ⟨x, w⟩ := u
  have hR : R w = ((P.symm (fBC w)).2, (N (0, w)).2.2) := hRl w
  have hP2 : P (x, (P.symm (fBC w)).2) = fA x + fBC w := by
    rw [hP, hPsymm]
    simp
  simp only [onAB, onBC, hR, hP2]
  rw [hsplit x w, hfA, hfBC]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
  · simp [hi' x]

lemma step1 {a b c : ℕ} (hb : 2 * c ≤ b) (M : V a b c ≃ₗ[ZMod 2] V a b c) :
    ∃ Qinv : (Register a × Register b) ≃ₗ[ZMod 2] (Register a × Register b),
      (∀ x : Register a, (M (onAB Qinv (x, 0, 0))).2.2 = 0) ∧
      (∀ z : Register c, ∃ w : Register b × Register c, M (onAB Qinv (0, w)) = (0, 0, z)) := by
  let ιAB : (Register a × Register b) →ₗ[ZMod 2] V a b c :=
    LinearMap.prod (LinearMap.fst _ _ _) ((LinearMap.inl _ _ _).comp (LinearMap.snd _ _ _))
  let πAB : V a b c →ₗ[ZMod 2] Register a × Register b :=
    LinearMap.prod (LinearMap.fst _ _ _) ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  let L : (Register a × Register b) →ₗ[ZMod 2] Register c :=
    ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)).comp
      ((M : V a b c →ₗ[ZMod 2] V a b c).comp ιAB)
  let K' : Register c →ₗ[ZMod 2] (Register a × Register b) :=
    πAB.comp ((M.symm : V a b c →ₗ[ZMod 2] V a b c).comp
      ((LinearMap.inr _ _ _).comp (LinearMap.inr _ _ _)))
  have hL : ∀ p, L p = (M (p.1, p.2, 0)).2.2 := fun p => rfl
  have hK : ∀ z, K' z = ((M.symm (0, 0, z)).1, (M.symm (0, 0, z)).2.1) := fun z => rfl
  obtain ⟨W, hWdef⟩ : ∃ W, W = LinearMap.ker L := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U, U = LinearMap.range K' := ⟨_, rfl⟩
  have hW : a + b ≤ Module.finrank (ZMod 2) W + c := by
    rw [hWdef]
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank (ZMod 2) (LinearMap.range L) ≤ c := by
      calc _ ≤ Module.finrank (ZMod 2) (Register c) := Submodule.finrank_le _
        _ = c := by simp
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at h1
    omega
  have hU : Module.finrank (ZMod 2) U ≤ c := by
    rw [hUdef]
    calc _ ≤ Module.finrank (ZMod 2) (Register c) := LinearMap.finrank_range_le K'
      _ = c := by simp
  obtain ⟨W₁, hdisj1, hsup1⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_left : W ⊓ U ≤ W)
  have hW₁le : W₁ ≤ W := hsup1 ▸ le_sup_right
  have hW₁U : Disjoint W₁ U := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    exact (Submodule.disjoint_def.mp hdisj1) v ⟨hW₁le hv1, hv2⟩ hv1
  have hrk1 : Module.finrank (ZMod 2) (W ⊓ U : Submodule (ZMod 2) _) +
      Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) W := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ U) W₁
    rw [hsup1, hdisj1.eq_bot, finrank_bot] at this
    omega
  have hrk2 : Module.finrank (ZMod 2) (W ⊓ U : Submodule (ZMod 2) _) ≤ c :=
    le_trans (Submodule.finrank_mono inf_le_right) hU
  have ha : a ≤ Module.finrank (ZMod 2) W₁ := by omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank ha
  let A' : Submodule (ZMod 2) (Register a × Register b) :=
    Submodule.span (ZMod 2) (Set.range (fun i => (f i : Register a × Register b)))
  have hA'le : A' ≤ W₁ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (f i).2
  have hA'rk : Module.finrank (ZMod 2) A' = a := by
    rw [finrank_span_eq_card]
    · simp
    · exact hf.map' W₁.subtype (Submodule.ker_subtype _)
  have hA'U : Disjoint U A' := (hW₁U.mono_left hA'le).symm
  obtain ⟨B', hUB', hcompl⟩ := hA'U.exists_isCompl
  have hB'rk : Module.finrank (ZMod 2) B' = b := by
    have := Submodule.finrank_add_eq_of_isCompl hcompl
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at this
    omega
  let eA : Register a ≃ₗ[ZMod 2] A' := LinearEquiv.ofFinrankEq _ _ (by simp [hA'rk])
  let eB : Register b ≃ₗ[ZMod 2] B' := LinearEquiv.ofFinrankEq _ _ (by simp [hB'rk])
  let Qinv : (Register a × Register b) ≃ₗ[ZMod 2] (Register a × Register b) :=
    (eA.prodCongr eB).trans (Submodule.prodEquivOfIsCompl A' B' hcompl.symm)
  have hQ : ∀ x y, Qinv (x, y) = (eA x : Register a × Register b) + (eB y : _) :=
    fun x y => rfl
  refine ⟨Qinv, fun x => ?_, fun z => ?_⟩
  · have hmem : Qinv (x, 0) ∈ W := by
      rw [hQ, map_zero, Submodule.coe_zero, add_zero]
      exact hW₁le (hA'le (eA x).2)
    have h1 : L (Qinv (x, 0)) = 0 := by
      rw [hWdef] at hmem
      exact hmem
    rw [hL] at h1
    exact h1
  · have hu : K' z ∈ B' := hUB' (hUdef ▸ ⟨z, rfl⟩)
    refine ⟨(eB.symm ⟨K' z, hu⟩, (M.symm (0, 0, z)).2.2), ?_⟩
    have hQy : Qinv (0, eB.symm ⟨K' z, hu⟩) = K' z := by
      rw [hQ, map_zero, Submodule.coe_zero, zero_add, LinearEquiv.apply_symm_apply]
    have h2 : onAB Qinv (0, eB.symm ⟨K' z, hu⟩, (M.symm (0, 0, z)).2.2) = M.symm (0, 0, z) := by
      simp only [onAB]
      rw [hQy, hK]
    rw [h2, LinearEquiv.apply_symm_apply]

end P2M_ac3bc93b

open P2M_ac3bc93b

theorem solution (a b c : ℕ) (hb : 2*c ≤ b)
    (M : (Register a × (Register b × Register c)) ≃ₗ[ZMod 2]
      (Register a × (Register b × Register c))) :
    ∃ P Q : (Register a × Register b) ≃ₗ[ZMod 2] (Register a × Register b),
    ∃ R : (Register b × Register c) ≃ₗ[ZMod 2] (Register b × Register c),
      ∀ v, M v = onAB P (onBC R (onAB Q v)) := by
  obtain ⟨Qinv, hi, hii⟩ := step1 hb M
  let N : V a b c ≃ₗ[ZMod 2] V a b c := (onABL Qinv).trans M
  have hN : ∀ v, N v = M (onAB Qinv v) := fun v => rfl
  obtain ⟨P, R, hPR⟩ := step2 N (fun x => by rw [hN]; exact hi x)
    (fun z => by
      obtain ⟨w, hw⟩ := hii z
      exact ⟨w, by rw [hN]; exact hw⟩)
  refine ⟨P, Qinv.symm, R, fun v => ?_⟩
  have h1 : M v = N (onAB Qinv.symm v) := by
    rw [hN]
    congr 1
    simp [onAB]
  rw [h1, hPR]
