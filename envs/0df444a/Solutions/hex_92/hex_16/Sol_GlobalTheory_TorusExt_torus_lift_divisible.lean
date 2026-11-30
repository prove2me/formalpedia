-- Prove2me | solution 1 for GlobalTheory.TorusExt.torus_lift_divisible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:16.740578+00:00
-- url     : https://prove2.me/submissions/f9323328-558f-450a-8f98-726ac083a8dd

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Theorems.hex_25.hex_49.Thm_GlobalTheory_TorusExt_IsTorusPtF_fun_unique
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_TorusExt_isTorusPtF_torusPt
import Theorems.hex_3a.hex_39.Thm_GlobalTheory_TorusExt_isTorusPtF_iff_eq
import Theorems.hex_9c.hex_8f.Thm_GlobalTheory_TorusExt_exists_isTorusPtF_of_b
import Theorems.hex_ec.hex_64.Thm_GlobalTheory_TorusExt_IsTorusPtF_gtAct_iff
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_56.hex_56.Thm_GlobalTheory_TorusExt_exists_nsmul_eq
import Theorems.hex_0a.hex_24.Thm_GlobalTheory_TorusExt_exists_qkPt_of_torsion
import Theorems.hex_97.hex_dc.Thm_GlobalTheory_TorusExt_exists_qkPt
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
namespace GlobalTheory.TorusExt
theorem _root_.solution (hG : GlobalFnsSt) (hM : MulNSt) {R : Type} [CommRing R] [IsDomain R]
    (hR : IsNoetherianRing R ∨ PolBaseChangeSt) (D : DegPre R) (hB : D.TauBimult) (F : Type) [Field F] [IsAlgClosed F]
    [Algebra (FractionRing R) F] :
    ((∀ t : Multiplicative D.X →* Fˣ, ∃! g : GtPtF D F, IsTorusPtF g fun χ => t (Multiplicative.ofAdd χ)) ∧
      (∀ (g : GtPtF D F) (t t' : D.X → F), IsTorusPtF g t → IsTorusPtF g t' → t = t') ∧
      (∀ (g g' g'' : GtPtF D F) (t t' : D.X → F), IsTorusPtF g t → IsTorusPtF g' t' →
        (g.IsAdd g' g'' ↔ IsTorusPtF g'' (t * t'))) ∧
      (∀ g : GtPtF D F, g.b = DegPre.zeroF D F →
        ∃ t : Multiplicative D.X →* Fˣ, IsTorusPtF g fun χ => t (Multiplicative.ofAdd χ)) ∧
      ∀ (O : Type) [CommRing O] [StarRing O] [Module O D.X] (oa : D.OAct O) (a : O) (g g' : GtPtF D F) (t : D.X → F),
        IsTorusPtF g t → (GtAct oa a g g' ↔ IsTorusPtF g' fun χ => t (star a • χ))) ∧
    (∀ b : TF (R := R) F ⟶ D.P.A, ∃ g : GtPtF D F, g.b = b) ∧
    ∀ n : ℕ, n ≠ 0 → (∀ h : GtPtF D F, ∃ g, GtPtF.IsNsmul n g h) ∧ (∀ y : D.X, ∃ q : QkPt D F n, q.y = y) ∧
      ∀ b : TF (R := R) F ⟶ D.P.A, b ^ n = 1 → ∃ q : QkPt D F n, q.y = 0 ∧ q.g.b = b :=
  ⟨⟨fun t => ⟨_, isTorusPtF_torusPt t, fun g h => (isTorusPtF_iff_eq g t).1 h⟩, fun _ _ _ => IsTorusPtF.fun_unique,
      fun _ _ _ _ _ h h' => (isAdd_iff_eq _ _ _).trans ⟨fun e => e ▸ h.add h', fun e => e.unique (h.add h')⟩,
      fun _ => exists_isTorusPtF_of_b, fun _ _ _ _ oa a _ g' _ h => h.gtAct_iff hG oa a g'⟩, exists_lift,
    fun _ hn => ⟨fun h => (exists_nsmul_eq hM hR hn h).imp fun _ e => (isNsmul_iff_eq _ _ _).2 e.symm,
      exists_qkPt hM hR hB hn, fun _ => exists_qkPt_of_torsion hB hn⟩⟩
end GlobalTheory.TorusExt
