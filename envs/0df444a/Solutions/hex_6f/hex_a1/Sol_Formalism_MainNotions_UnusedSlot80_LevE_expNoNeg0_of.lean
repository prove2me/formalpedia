-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevE.expNoNeg0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:37:54.944672+00:00
-- url     : https://prove2.me/submissions/ad18541e-7326-480e-9707-068c44174b2a

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Theorems.hex_34.hex_64.Thm_Formalism_MainNotions_UnusedSlot80_LevE_smulS_vanish
import Theorems.hex_21.hex_9e.Thm_Formalism_MainNotions_UnusedSlot80_LevE_LB_map
import Theorems.hex_da.hex_1d.Thm_Formalism_MainNotions_UnusedSlot80_LevE_levB_frame
import Theorems.hex_29.hex_2f.Thm_Formalism_MainNotions_UnusedSlot80_LevE_coeff_lev_q_pow
import Theorems.hex_e4.hex_50.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_resc
import Theorems.hex_b6.hex_ea.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_letter_of_Nl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevE
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B))
variable {W levB}
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevE
theorem _root_.solution (Ti : Comparison₂ W levB) (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    (hp0 : ((PD.p : ℕ) : O) ≠ 0)
    (h5 : ∀ (T : LocLat G Qp LL O) (M h : ZMod n → ℕ), IsCrys PD T.ρ →
      Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h → Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h) : ExpNoNeg0 W levB := by
  intro A hA c' hc' T hT e ζ hζ y hy m hZ r hr
  rw [levB_frame Ti hs hR hp0 h5 A hA c' hc' T hT e ζ hζ y hy m hZ]
  have hyl : (letE c' : LetA O n) • (⟨y, hy.1.1⟩ : ↥(W.N T)) = ⟨y, hy.1.1⟩ :=
    Subtype.ext (Formalism.MainNotions.UnusedSlot80.ArcF.letter_of_Nl W T c' hy.2)
  have hLB : LB 0 (resc ((PD.p : LL) ^ (e + 1)) (fun k => ((Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V)) ^ (e + 1))
      (levB T c' 1 ⟨y, hy.1.1⟩ k))) :=
    LB_resc (LB_map _ (fun k hk => by rw [← hyl]; exact Ti.hneg T hT.1 c' _ k hk)) _
  exact smulS_vanish hLB (fun i hi => by rw [map_mul]; exact coeff_lev_q_pow Ti _ ζ hζ m _ i hi) r hr
end Formalism.MainNotions.UnusedSlot80.LevE
