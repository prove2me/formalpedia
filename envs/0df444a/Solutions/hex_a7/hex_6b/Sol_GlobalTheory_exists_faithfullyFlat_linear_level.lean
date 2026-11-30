-- Prove2me | solution 1 for GlobalTheory.exists_faithfullyFlat_linear_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:35:01.780637+00:00
-- url     : https://prove2.me/submissions/58817ad5-892a-45b8-8421-cde527c925b4

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_87.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsIdempotentElemRangeSpMapSubset
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FaithfullyFlatPointsBaseChangeDescent
import Definitions.hex_a2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFlatUniversalTorsionTuple
import Definitions.hex_a8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFaithfullyFlatFullLinearLevelStructure
import Theorems.hex_c7.hex_05.Thm_GlobalTheory_LevelFlat_exists_finite_quotient
import Theorems.hex_38.hex_12.Thm_GlobalTheory_LevelFlat_exists_element
import Theorems.hex_45.hex_a7.Thm_GlobalTheory_LevelFlat_lin_of_generators
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_31.hex_c7.Thm_GlobalTheory_exists_flat_universal_torsion_tuple
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
namespace LevelFlat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
private lemma spMap_comp_moduli_spaces {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    (f : R →+* R') (g : R' →+* R'') : spMap (g.comp f) = spMap g ≫ spMap f := by
  simp [spMap, CommRingCat.ofHom_comp]
private lemma modN_add' {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {k : ℕ} {x y : Dw.La} (hx : Dw.ModN k x) (hy : Dw.ModN k y) :
    Dw.ModN k (x + y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u + v, (smul_add k u v).symm⟩
private lemma modN_neg' {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {k : ℕ} {x : Dw.La} (hx : Dw.ModN k x) : Dw.ModN k (-x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨-u, (smul_neg k u).symm⟩
private lemma modN_smul' {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {k : ℕ} (o : 𝓞 E) {x : Dw.La} (hx : Dw.ModN k x) : Dw.ModN k (o • x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨o • u, smul_comm o k u⟩
end LevelFlat
end GlobalTheory
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open LevelFlat
namespace GlobalTheory
theorem _root_.solution :
    Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (S : Type) [CommRing S] (x0 : Sp S ⟶ Xo.X) (k : ℕ), 0 < k → ∃ (B : Type) (_ : CommRing B) (φ : S →+* B) (ev : Dw.La → (ptO Xo (spMap φ ≫ x0) ⟶ Xo.univ.t.G)), φ.FaithfullyFlat ∧ (∀ a b, ev (a + b) = ev a * ev b) ∧ (∀ (o : 𝓞 E) a, ev (o • a) = ev a ≫ Xo.univ.t.act.act o) ∧ (∀ a, ev (k • a) = 1) ∧ ∀ (K : Type) [Field K] (χ : B →+* K) (a b : Dw.La), spMap χ ≫ (ev a).left = spMap χ ≫ (ev b).left → Dw.ModN k (a - b) := by
  intro hL E _ _ _ H Dw l Xo S _ x0 k hk
  classical
  obtain ⟨J, hJ, π, r, hπr, hπ⟩ := exists_finite_quotient Dw k hk
  obtain ⟨B, _, φ, w, hφ, hw, huniv⟩ :=
    exists_flat_universal_torsion_tuple hL E H Dw l Xo S x0 k hk J

  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (𝓞 E)).FG)
  have hgen : AddSubgroup.closure (t : Set (𝓞 E)) = ⊤ := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, ht]
    simp

  have hrep : ∀ a, Dw.ModN k (a - r (π a)) := fun a => (hπ a (r (π a))).mp (hπr (π a)).symm

  let fa : (J × J) ⊕ (t × J) → (ptO Xo (spMap φ ≫ x0) ⟶ Xo.univ.t.G) :=
    Sum.elim (fun p => w (π (r p.1 + r p.2))) (fun q => w (π ((q.1 : 𝓞 E) • r q.2)))
  let fb : (J × J) ⊕ (t × J) → (ptO Xo (spMap φ ≫ x0) ⟶ Xo.univ.t.G) :=
    Sum.elim (fun p => w p.1 * w p.2) (fun q => w q.2 ≫ Xo.univ.t.act.act (q.1 : 𝓞 E))

  let fc : {p : J × J // p.1 ≠ p.2} → (ptO Xo (spMap φ ≫ x0) ⟶ Xo.univ.t.G) := fun p => w p.1.1
  let fd : {p : J × J // p.1 ≠ p.2} → (ptO Xo (spMap φ ≫ x0) ⟶ Xo.univ.t.G) := fun p => w p.1.2
  have hfa : ∀ i, fa i ^ k = 1 := by
    rintro (p | q) <;> exact hw _
  have hfb : ∀ i, fb i ^ k = 1 := by
    rintro (p | q)
    · show (w p.1 * w p.2) ^ k = 1
      rw [mul_pow, hw, hw, _root_.mul_one]
    · show (w q.2 ≫ Xo.univ.t.act.act (q.1 : 𝓞 E)) ^ k = 1
      have := Xo.univ.t.act.hom (q.1 : 𝓞 E)
      rw [← MonObj.pow_comp, hw, MonObj.one_comp]
  obtain ⟨e, he1, he2⟩ := exists_element hL Xo B (spMap φ ≫ x0) k hk _ _ fa fb fc fd hfa hfb
    (fun p => hw _) (fun p => hw _)
  set B' := Localization.Away e
  set alg := algebraMap B B'
  have halg : spMap alg ≫ (spMap φ ≫ x0) = spMap (alg.comp φ) ≫ x0 := by
    rw [spMap_comp_moduli_spaces φ alg, Category.assoc]
  let m : ptO Xo (spMap (alg.comp φ) ≫ x0) ⟶ ptO Xo (spMap φ ≫ x0) := Over.homMk (spMap alg) halg
  have hm : ∀ f : ptO Xo (spMap φ ≫ x0) ⟶ Xo.univ.t.G, (m ≫ f).left = spMap alg ≫ f.left := by
    intro f; rfl
  have hunit : IsUnit (alg e) := IsLocalization.Away.algebraMap_isUnit e
  obtain ⟨heq, hne⟩ := he1 B' alg hunit
  have heq' : ∀ i, m ≫ fa i = m ≫ fb i := fun i =>
    Over.OverMorphism.ext (by rw [hm, hm]; exact heq i)
  let ev : Dw.La → (ptO Xo (spMap (alg.comp φ) ≫ x0) ⟶ Xo.univ.t.G) := fun a => m ≫ w (π a)
  have hadd : ∀ a b, ev (a + b) = ev a * ev b := by
    intro a b
    have hab : π (a + b) = π (r (π a) + r (π b)) := by
      rw [hπ]
      have := modN_add' (hrep a) (hrep b)
      convert this using 1
      abel
    show m ≫ w (π (a + b)) = (m ≫ w (π a)) * (m ≫ w (π b))
    rw [hab, ← MonObj.comp_mul]
    exact heq' (Sum.inl (π a, π b))
  have hev0 : ev 0 = 1 := by
    have h0 := hadd 0 0
    rw [add_zero] at h0
    exact mul_left_cancel (a := ev 0) (by rw [_root_.mul_one]; exact h0.symm)
  have hpow : ∀ (n : ℕ) a, ev (n • a) = ev a ^ n := by
    intro n a
    induction n with
    | zero => rw [zero_smul, pow_zero, hev0]
    | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
  refine ⟨B', inferInstance, alg.comp φ, ev, ?_, hadd, ?_, ?_, ?_⟩
  ·
    rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    refine ⟨RingHom.Flat.comp hφ ?_, ?_⟩
    · exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B' (Submonoid.powers e))
    · intro p
      set κ := p.asIdeal.ResidueField
      set Kp := AlgebraicClosure κ
      set ψ : S →+* Kp := (algebraMap κ Kp).comp (algebraMap S κ) with hψ
      set xp : Sp Kp ⟶ Xo.X := spMap ψ ≫ x0
      have hβ : xp ≫ Xo.s = spMap (Spec.preimage (xp ≫ Xo.s)).hom := by
        simp [spMap]
      obtain ⟨_, I, _, _, _⟩ := Xo.univ.geom Kp xp _ hβ
      let u : J → (ptO Xo (spMap ψ ≫ x0) ⟶ Xo.univ.t.G) := fun j => I.ev k (r j)
      have hu : ∀ j, u j ^ k = 1 := fun j => (I.onto k hk (u j)).mpr ⟨r j, rfl⟩
      obtain ⟨χ, hχφ, hχu⟩ := huniv Kp ψ u hu
      have hmχ : spMap χ ≫ (spMap φ ≫ x0) = spMap ψ ≫ x0 := by
        rw [← hχφ, spMap_comp_moduli_spaces φ χ, Category.assoc]
      let mχ : ptO Xo (spMap ψ ≫ x0) ⟶ ptO Xo (spMap φ ≫ x0) := Over.homMk (spMap χ) hmχ
      have hmχw : ∀ j, mχ ≫ w j = u j := fun j =>
        Over.OverMorphism.ext (by rw [hχu j]; rfl)

      have hIeq : ∀ a b, I.ev k a = I.ev k b ↔ Dw.ModN k (a - b) := by
        intro a b
        have hsplit := I.add k (a - b) b
        rw [sub_add_cancel] at hsplit
        show _ ↔ ∃ c, a - b = k • c
        rw [← I.ker k hk (a - b)]
        constructor
        · intro h
          rw [h] at hsplit
          exact mul_right_cancel (b := I.ev k b) (by rw [_root_.one_mul]; exact hsplit.symm)
        · intro h
          rw [hsplit, h, _root_.one_mul]
      have hrepI : ∀ c, I.ev k (r (π c)) = I.ev k c := fun c => by
        rw [hIeq]
        have := modN_neg' (hrep c)
        rwa [neg_sub] at this
      have hχe : IsUnit (χ e) := by
        apply he2 Kp χ
        · rintro (⟨j1, j2⟩ | ⟨o, j⟩)
          · have h1 : mχ ≫ w (π (r j1 + r j2)) = mχ ≫ (w j1 * w j2) := by
              rw [MonObj.comp_mul, hmχw, hmχw, hmχw]
              show I.ev k (r (π (r j1 + r j2))) = I.ev k (r j1) * I.ev k (r j2)
              rw [hrepI, I.add]
            exact congrArg (fun f => f.left) h1
          · have h1 : mχ ≫ w (π ((o : 𝓞 E) • r j)) =
                mχ ≫ (w j ≫ Xo.univ.t.act.act (o : 𝓞 E)) := by
              rw [← Category.assoc, hmχw, hmχw]
              show I.ev k (r (π ((o : 𝓞 E) • r j))) = I.ev k (r j) ≫ Xo.univ.t.act.act (o : 𝓞 E)
              rw [hrepI, I.lin]
            exact congrArg (fun f => f.left) h1
        · rintro ⟨⟨j1, j2⟩, hj⟩ h
          apply hj
          have h1 : mχ ≫ w j1 = mχ ≫ w j2 := Over.OverMorphism.ext h
          rw [hmχw, hmχw] at h1
          have h2 := (hIeq _ _).mp h1
          rw [← hπr j1, ← hπr j2]
          exact (hπ _ _).mpr h2
      refine ⟨⟨RingHom.ker (IsLocalization.Away.lift e hχe),
        RingHom.ker_isPrime (IsLocalization.Away.lift e hχe)⟩, ?_⟩
      ext x
      simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker]
      rw [← RingHom.comp_apply, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, hχφ, hψ,
        RingHom.comp_apply, map_eq_zero_iff _ (algebraMap κ Kp).injective,
        Ideal.algebraMap_residueField_eq_zero]
  ·
    intro o a
    refine lin_of_generators Xo.univ.t.act ev hadd hgen ?_ o a
    intro o ho a
    have hoa : π (o • a) = π (o • r (π a)) := by
      rw [hπ, ← smul_sub]
      exact modN_smul' o (hrep a)
    show m ≫ w (π (o • a)) = (m ≫ w (π a)) ≫ Xo.univ.t.act.act o
    rw [hoa, Category.assoc]
    exact heq' (Sum.inr (⟨o, ho⟩, π a))
  ·
    intro a
    rw [hpow]
    show (m ≫ w (π a)) ^ k = 1
    rw [← MonObj.comp_pow, hw, MonObj.comp_one]
  ·
    intro K _ χ a b hab
    by_contra hnab
    have hne' : π a ≠ π b := fun h => hnab ((hπ a b).mp h)
    have hK : IsUnit ((χ.comp alg) e) := hunit.map χ
    have := (he1 K (χ.comp alg) hK).2 inferInstance ⟨(π a, π b), hne'⟩
    apply this
    show spMap (χ.comp alg) ≫ (w (π a)).left = spMap (χ.comp alg) ≫ (w (π b)).left
    rw [spMap_comp_moduli_spaces alg χ, Category.assoc, Category.assoc]
    exact hab
end GlobalTheory
