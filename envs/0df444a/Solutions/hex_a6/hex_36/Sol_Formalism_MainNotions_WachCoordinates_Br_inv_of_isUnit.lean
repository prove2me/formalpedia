-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.inv_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:18:38.439474+00:00
-- url     : https://prove2.me/submissions/54c1944d-27ac-40c2-a77d-d5649be7c5e9

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_33.hex_32.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_letter
import Theorems.hex_1d.hex_39.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_surj
import Theorems.hex_8d.hex_9b.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_BaseId__A___9a18b4306c32
import Theorems.hex_93.hex_cc.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_Coord_t___7391a3013198


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (C : Coord W I T) (a : PowerSeries O)
    (hu : IsUnit (algebraMap (LetA O n) W.EE (I.d a))) : (latOf C).Inv a := by
  have hcancel : ∀ x y : W.DD T, I.d a • x = I.d a • y → x = y := by
    intro x y h
    rw [← algebraMap_smul W.EE (I.d a) x, ← algebraMap_smul W.EE (I.d a) y] at h
    exact hu.smul_left_cancel.1 h
  constructor
  · intro x y h
    apply C.t_inj 0
    apply hcancel
    rw [← C.t_smul, ← C.t_smul]
    exact congrArg _ h
  · intro x
    obtain ⟨u, hu'⟩ := hu
    have hay : I.d a • (((u⁻¹ : W.EEˣ) : W.EE) • C.t 0 x) = C.t 0 x := by
      rw [← algebraMap_smul W.EE (I.d a), ← hu', smul_smul, Units.mul_inv, one_smul]
    obtain ⟨z, hz⟩ := C.t_surj 0 (((u⁻¹ : W.EEˣ) : W.EE) • C.t 0 x)
      (by
        apply hcancel
        rw [smul_comm, hay, C.t_letter])
      (by
        intro δ hδ
        apply hcancel
        have h1 : W.γD T δ (I.d a • (((u⁻¹ : W.EEˣ) : W.EE) • C.t 0 x)) =
            I.d a • W.γD T δ (((u⁻¹ : W.EEˣ) : W.EE) • C.t 0 x) := by
          rw [γD_smulA, I.γA_Δ δ hδ]
        rw [← h1, hay, C.t_Δ 0 x δ hδ])
    exact ⟨z, C.t_inj 0 (by rw [C.t_smul, hz, hay])⟩
end Formalism.MainNotions.WachCoordinates.Br
