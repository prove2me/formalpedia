-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.exists_eq_prod_mul_of_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:52:32.44986+00:00
-- url     : https://prove2.me/submissions/f0b8e587-ee20-4ec1-bf20-c742871a6925

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_7c.hex_08.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_upi_prod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_8e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_dvd_of_UPi
import Theorems.hex_72.hex_4e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_nzd_O
import Theorems.hex_ae.hex_fa.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_pow_cancel
import Theorems.hex_8a.hex_97.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_mem_A__of_p_pow_667f548a2de6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O))) (e : ℕ) (E : ℕ → ℕ) (κ : ℕ)
    {x Z : LetA O n} (hZ : Z ∈ W.AΔ)
    (h : ((PD.p : ℕ) : LetA O n) ^ κ * x = (∏ s ∈ Finset.range e, ps W s ^ E s) * Z) :
    ∃ Z' ∈ W.AΔ, x = (∏ s ∈ Finset.range e, ps W s ^ E s) * Z' := by
  have hO := Formalism.MainNotions.UnusedSlot80.SatW.p_nzd_O W hinj
  obtain ⟨Z', hZ'⟩ := Formalism.MainNotions.UnusedSlot80.SatW.dvd_of_UPi hO (upi_prod W hR e E) κ Z x h
  refine ⟨Z', Formalism.MainNotions.UnusedSlot80.SatW.mem_AΔ_of_p_pow W hO κ (hZ' ▸ hZ), ?_⟩
  apply Formalism.MainNotions.UnusedSlot80.SatW.p_pow_cancel hO κ
  rw [h, hZ']
  ring
end Formalism.MainNotions.UnusedSlot80.UnivF
