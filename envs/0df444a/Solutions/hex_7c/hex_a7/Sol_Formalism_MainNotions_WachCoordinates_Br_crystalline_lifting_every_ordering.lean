-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.crystalline_lifting_every_ordering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:35:37.747576+00:00
-- url     : https://prove2.me/submissions/d24b1e16-568c-4a99-84eb-c9aa55cc9875

import Definitions.hex_17.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThmELiftAtOf
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Definitions.hex_2b.hex_4e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusCocycleOfRhoData
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
import Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
import Theorems.hex_4b.hex_9e.Thm_Formalism_MainNotions_WachCoordinates_Br_crystalline_lifting_second_form
import Theorems.hex_3b.hex_3c.Thm_Formalism_MainNotions_WachCoordinates_Br_exists_rot
import Theorems.hex_84.hex_16.Thm_Formalism_MainNotions_WachCoordinates_Br_thmELiftAt_rot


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
attribute [instance] BrData2.ksRing BrData2.ksAlg
variable [Fintype (K →ₐ[Qp] LL)]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution {Cc : ℝ} (H : BrHyp2 W Cc) (emb : ZMod n → (K₀ →ₐ[Qp] LL)) :
    ThmELiftAt PD (O := O) n emb v := by
  intro hL
  obtain ⟨a, rfl⟩ := exists_rot (PD := PD) W.emb_bij.2 hL.2.2.2.2.1 W.emb_σ
  exact thmELiftAt_rot W.emb a (crystalline_lifting_second_form H) hL
end Formalism.MainNotions.WachCoordinates.Br
