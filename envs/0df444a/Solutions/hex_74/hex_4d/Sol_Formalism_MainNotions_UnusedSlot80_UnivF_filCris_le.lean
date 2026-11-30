-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.filCris_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:36:59.31577+00:00
-- url     : https://prove2.me/submissions/f993f5a5-f3d0-45b3-80cd-d029b0c01f22

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_5c.hex_36.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_fildR_const
import Theorems.hex_f6.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC__Over_alg_5fb34176e3b5
import Theorems.hex_57.hex_fd.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC___DdRE_6afb1fc4214e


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
theorem _root_.solution (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (T : LocLat G Qp LL O) (i : ZMod n) (u w : ℤ)
    (huw : u ≤ w)
    (hj : ∀ a, IsJumpV PD T.ρ (Formalism.MainNotions.UnusedSlot80.UnivC.τOver W hCA.1 i) a → u ≤ a → w ≤ a) :
    FilCris PD T.ρ u ⊓ DcrisL PD T.ρ (W.emb i) ≤ FilCris PD T.ρ w ⊓ DcrisL PD T.ρ (W.emb i) := by
  intro y hy
  obtain ⟨hyF, hyD⟩ := Submodule.mem_inf.1 hy
  have h1 := Formalism.MainNotions.UnusedSlot80.UnivC.ι_DdRE T.ρ (W.emb i) (Formalism.MainNotions.UnusedSlot80.UnivC.τOver W hCA.1 i)
    (Formalism.MainNotions.UnusedSlot80.UnivC.τOver_alg W hCA.1 i) hCA.1.2 hyD
  have h2 : ιV PD (LL := LL) (V := T.V) y ∈ FildR PD T.ρ (Formalism.MainNotions.UnusedSlot80.UnivC.τOver W hCA.1 i) u :=
    Submodule.mem_inf.2 ⟨h1, (Submodule.mem_inf.1 hyF).2⟩
  rw [← fildR_const PD T.ρ _ u w huw hj] at h2
  exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hyF).1,
    (Submodule.mem_inf.1 h2).2⟩, hyD⟩
end Formalism.MainNotions.UnusedSlot80.UnivF
