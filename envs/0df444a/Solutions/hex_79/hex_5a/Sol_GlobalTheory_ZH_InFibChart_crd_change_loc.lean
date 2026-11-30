-- Prove2me | solution 1 for GlobalTheory.ZH.InFibChart.crd_change_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:59.666131+00:00
-- url     : https://prove2.me/submissions/2aee8845-6215-485a-b4f5-7049a07947c8

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Theorems.hex_fc.hex_19.Thm_GlobalTheory_ZH_CrdCalc_crd_unique
import Theorems.hex_90.hex_62.Thm_GlobalTheory_ZH_CrdCalc_isUnit_valR_iff
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.InFibChart
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J} (Q : Clos ρ M U₀ EE)
namespace GlobalTheory.ZH.InFibChart
theorem _root_.solution (l l' : Q.Λ) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    (y : Sp R ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme) (y' : Sp R ⟶ (Q.P.hom ⁻¹ᵁ Q.W l').toScheme) (t : Sp R ⟶ M.Z)
    (hy : y' ≫ (Q.P.hom ⁻¹ᵁ Q.W l').ι = y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι)
    (ht : y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom = t) (q : Sp R) (hq : t q = genericPoint M.Z)
    {z : M.Z} (hz : t (IsLocalRing.closedPoint R) ⤳ z) (hl : z ∈ Q.W l) (hl' : z ∈ Q.W l')
    (g : Matrix S.J S.J (M.O z))
    (hg : (Q.c l).map (valF M.pt (Q.W l)) = (Q.c l').map (valF M.pt (Q.W l')) * g.map (↑))
    {w w' : S.J → R} (hw : Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) y w)
    (hw' : Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l').ι) (Q.σ l') y' w') :
    ∃ u : Rˣ, ∀ j, w' j = (u : R) * (g.map (RatModel.valLoc t z hz)).mulVec w j := by
  have ht' : y' ≫ (Q.P.hom ⁻¹ᵁ Q.W l').ι ≫ Q.P.hom = t := by
    rw [← Category.assoc, hy, Category.assoc, ht]
  have h1 := Q.rel l R y w hw
  have h2 := Q.rel l' R y' w' hw'
  rw [ht] at h1
  rw [ht', hy] at h2
  obtain ⟨u, hu⟩ := CrdCalc.crd_unique h1 h2
  refine ⟨u, ?_⟩
  let C : Matrix S.J S.J (M.O z) := Matrix.of fun i j => ⟨_, RatModel.valF_mem_O hl (Q.c l i j)⟩
  let C' : Matrix S.J S.J (M.O z) := Matrix.of fun i j => ⟨_, RatModel.valF_mem_O hl' (Q.c l' i j)⟩
  have hC : C = C' * g := by
    ext i j
    have := congrFun (congrFun hg i) j
    simpa [Matrix.mul_apply, C, C'] using this
  have e1 : (Q.c l).map (valR t (Q.W l)) = C.map (RatModel.valLoc t z hz) := by
    ext i j
    exact (RatModel.valLoc_valF t hz hl _).symm
  have e2 : (Q.c l').map (valR t (Q.W l')) = C'.map (RatModel.valLoc t z hz) := by
    ext i j
    exact (RatModel.valLoc_valF t hz hl' _).symm
  have hW : ⊤ ≤ t ⁻¹ᵁ Q.W l' := (CrdCalc.top_le_iff t _).2 (hz.mem_open (Q.W l').isOpen hl')
  have hdet : ((Q.c l').map (valR t (Q.W l'))).det ≠ 0 := by
    have e3 : (Q.c l').map (valR t (Q.W l')) = (CrdCalc.valHom t _ hW).mapMatrix (Q.c l') := by
      ext i j
      exact CrdCalc.valR_eq t _ hW _
    rw [e3, ← RingHom.map_det]
    intro h0
    have hpt : ⊤ ≤ M.pt ⁻¹ᵁ Q.W l' := M.top_le_preimage_pt (Q.ne l')
    have e4 : (Q.c l').map (valF M.pt (Q.W l')) = (CrdCalc.valHom M.pt _ hpt).mapMatrix (Q.c l') := by
      ext i j
      exact CrdCalc.valR_eq M.pt _ hpt _
    have h5 : IsUnit (valR M.pt (Q.W l') (Q.c l').det) := by
      rw [CrdCalc.valR_eq M.pt _ hpt, RingHom.map_det, ← e4]
      exact Matrix.isUnit_det_of_right_inverse (Q.c_inv l')
    have h6 : genericPoint M.Z ∈ M.Z.basicOpen (Q.c l').det := by
      rw [← M.pt_apply (IsLocalRing.closedPoint Ω)]
      exact (CrdCalc.isUnit_valR_iff M.pt _ hpt _).1 h5 (Set.mem_univ _)
    have h7 : (t.appLE (Q.W l') ⊤ hW).hom (Q.c l').det = 0 :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective (h0.trans (map_zero _).symm)
    have b := Scheme.basicOpen_appLE t ⊤ (Q.W l') hW (Q.c l').det
    have h8 : q ∈ (Sp R).basicOpen ((t.appLE (Q.W l') ⊤ hW).hom (Q.c l').det) :=
      b.ge ⟨trivial, show t q ∈ _ from hq ▸ h6⟩
    rw [h7, Scheme.basicOpen_zero] at h8
    exact h8
  have h9 : ((Q.c l').map (valR t (Q.W l'))).mulVec
      (w' - (u : R) • (g.map (RatModel.valLoc t z hz)).mulVec w) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, sub_eq_zero]
    funext j
    rw [hu j, e1, e2, hC, Matrix.map_mul]
    rfl
  have h10 := sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hdet h9)
  intro j
  rw [h10]
  rfl
end GlobalTheory.ZH.InFibChart
