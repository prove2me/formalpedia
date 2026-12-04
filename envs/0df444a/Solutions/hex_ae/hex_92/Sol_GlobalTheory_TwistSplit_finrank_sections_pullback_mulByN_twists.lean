-- Prove2me | solution 1 for GlobalTheory.TwistSplit.finrank_sections_pullback_mulByN_twists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:29.214938+00:00
-- url     : https://prove2.me/submissions/b33931b2-774e-4070-b4e4-cdf08993d5a5

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_9f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyEquivPiOfWeights
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSectionsPullbackMulByNTwists
import Theorems.hex_e9.hex_25.Thm_GlobalTheory_TwistSplit_tr_smul
import Theorems.hex_a9.hex_30.Thm_GlobalTheory_TwistSplit_tr_add
import Theorems.hex_f5.hex_62.Thm_GlobalTheory_TwistSplit_tr_tr
import Theorems.hex_4d.hex_3e.Thm_GlobalTheory_TwistSplit_tr_id
import Theorems.hex_4e.hex_de.Thm_GlobalTheory_TwistSplit_exists_weight_map
import Theorems.hex_7f.hex_39.Thm_GlobalTheory_TwistSplit_exists_units
import Theorems.hex_d2.hex_08.Thm_GlobalTheory_TwistSplit_transl_mulA
import Theorems.hex_ec.hex_31.Thm_GlobalTheory_TwistSplit_descends_mulA
import Theorems.hex_d9.hex_71.Thm_GlobalTheory_TwistSplit_exists_gen_weight
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ed.hex_1c.Thm_GlobalTheory_MulSplit_nonempty_equiv_pi_of_weights
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_2c.hex_f0.Thm_GlobalTheory_SecDim_lineBundle_global_sections_functionField_iff
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_d0.hex_f5.Thm_GlobalTheory_torsion_invariant_descends
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.TwistSplit
open GlobalTheory.MulSplit GlobalTheory.SecDim
namespace GlobalTheory.TwistSplit
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (M : LB P.A.left) (k r : ℕ), M.IsLB → (k : K) ≠ 0 → (∀ y : 𝟙_ (Over (Sp K)) ⟶ P.A, y ^ k = 1 → SectionsHaveFiniteDimension P.A.hom (LB.div M (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, ((toUnit P.A ≫ y) * 𝟙 P.A).left] ![1, -1])) r) → SectionsHaveFiniteDimension P.A.hom (M.pull (Out.mulA P.A k).left) (k ^ (2 * P.g) * r) := by
  intro h₁ h₂ K _ _ P M k r hM hk hr
  haveI := P.isAb.comm
  haveI : NeZero (k : K) := ⟨hk⟩
  haveI : NeZero k := .of_neZero_natCast K
  obtain ⟨rig, hrig⟩ := P.rigid
  let L : RigLB P.A := ⟨P.L, rig, P.isLB, hrig⟩
  obtain ⟨⟨cb⟩, -⟩ := h₁.cube _ P L rfl
  have hD := descends_mulA k (torsion_invariant_descends (fun S _ P n hn =>
    let h := h₁.mulN S P n hn; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) K P k hk)
  let G : Subgroup (𝟙_ (Over (Sp K)) ⟶ P.A) := (powMonoidHom k).ker
  have hcard : Nat.card G = k ^ (2 * P.g) := (h₁.mulN _ P k NeZero.one_le).2.2.2.2 K (𝟙 _) hk
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (NeZero.ne k))
  haveI := Fintype.ofFinite G
  have hτq : ∀ y : {y : 𝟙_ (Over (Sp K)) ⟶ P.A // y ^ k = 1},
      ((toUnit P.A ≫ y.1) * 𝟙 P.A).left ≫ (Out.mulA P.A k).left = (Out.mulA P.A k).left :=
    fun y => transl_mulA _ k y.1 y.2
  letI := secModule P.A.hom (M.pull (Out.mulA P.A k).left)
  let ρ : Representation K G (M.pull (Out.mulA P.A k).left).Sec :=
    { toFun := fun y =>
        { toFun := tr (hτq ⟨y.1, y.2⟩)
          map_add' := tr_add _
          map_smul' := tr_smul P.A.hom _ (Over.w _) }
      map_one' := LinearMap.ext fun v => tr_id (hτq ⟨1, one_pow k⟩) (by
        rw [MonObj.comp_one, _root_.one_mul]; rfl) v
      map_mul' := fun x y => LinearMap.ext fun v => (tr_tr (hτq ⟨x.1, x.2⟩) (hτq ⟨y.1, y.2⟩) (hτq ⟨(x * y).1, (x * y).2⟩) (by
        rw [← Over.comp_left, MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit,
          ← _root_.mul_assoc, ← MonObj.comp_mul, _root_.mul_comm y.1]; rfl) v).symm }
  let p₀ : (𝟙_ (Over (Sp K))).left := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  have hT : ∀ p : (𝟙_ (Over (Sp K))).left, p = p₀ := fun p => Subsingleton.elim (α := PrimeSpectrum K) p p₀
  obtain ⟨e⟩ := nonempty_equiv_pi_of_weights (N := Fin r → K) k (Ne.isUnit hk) (fun g : G => Subtype.ext g.2) ρ ⊤
    (fun _ _ _ => trivial) (fun χ => by
      let eK : K →* Γ(Sp K, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.toMonoidHom
      obtain ⟨b, ⟨hb, hbχ⟩, -⟩ := h₂.charPair K P k hk (fun x => Units.map eK (χ ⟨x.1, x.2⟩))
        (fun x y => (congrArg (Units.map eK) (χ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)).trans (map_mul _ _ _))
      obtain ⟨w, hw, vw⟩ := exists_gen_weight h₁.globalFns P.isAb cb p₀ hT (toUnit P.A) (fun _ => comp_toUnit _) k b hb
      obtain ⟨u, hu, hχ⟩ := exists_units P.isLB _ _ hτq w hw
        (fun g z => cst (𝟙 _ ≫ P.A.hom) z (χ ⟨g.1, g.2⟩).val) (fun g z J hJ => by
          refine (congrArg Units.val (vw g.1 _ g.2 (hbχ ⟨g.1, g.2⟩) z J hJ)).trans ((Units.val_mul _ _).trans
            (congrArg (· * _) ((gs_unit _ z ⊤ trivial _).symm.trans ?_)))
          rw [Category.id_comp]
          rfl)
      obtain ⟨F, hadd, hsmul, hinj, hF⟩ := exists_weight_map hM (Semi.LB.isLB_linComb P.isLB _ _) hD hτq P.A.hom
        (Over.w _) u hu (fun g => (χ ⟨g.1, g.2⟩).val) hχ
      obtain ⟨E⟩ := (lineBundle_global_sections_functionField_iff _ _ _).1 (hr b hb)
      letI := secModule P.A.hom (LB.div M (LB.LinComb P.L (K := Fin 2)
        ![𝟙 P.A.left, ((toUnit P.A ≫ b) * 𝟙 P.A).left] ![1, -1]))
      refine ⟨LinearMap.comp ⟨⟨F, hadd⟩, hsmul⟩ E.toLinearMap, hinj.comp E.injective, fun v => ?_⟩
      refine Iff.trans ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨x, hx⟩ => ⟨E.symm x, ?_⟩⟩ ((hF v).trans
        ⟨fun h => ⟨trivial, fun g => h ⟨g.1, g.2⟩⟩, fun h g => h.2 ⟨g.1, g.2⟩⟩)
      exact (congrArg F (E.apply_symm_apply x)).trans hx)
  refine (lineBundle_global_sections_functionField_iff _ _ _).2 ⟨(LinearEquiv.ofFinrankEq _ (G → Fin r → K) ?_).trans (e.symm.trans Submodule.topEquiv)⟩
  simp [Module.finrank_pi_fintype, ← hcard]
end GlobalTheory.TwistSplit
