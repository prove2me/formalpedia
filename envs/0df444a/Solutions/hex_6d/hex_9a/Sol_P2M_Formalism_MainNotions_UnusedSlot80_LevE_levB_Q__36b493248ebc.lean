-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_LevE_levB_Q__36b493248ebc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:52.003175+00:00
-- url     : https://prove2.me/submissions/71f2aacd-dc4d-4bd7-9559-db352a4276ba

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_07.hex_04.Thm_Formalism_MainNotions_LiftingTheory_lifta_Q_eq
import Theorems.hex_bc.hex_ab.Thm_Formalism_MainNotions_LiftingTheory_wmap_Q_one
import Theorems.hex_ca.hex_d3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Q_eq_q
import Theorems.hex_eb.hex_d8.Thm_Formalism_MainNotions_WachCoordinates_Br_Q_eq_q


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
namespace Formalism.MainNotions.UnusedSlot80.LevE
theorem _root_.solution (Ti : Comparison₂ W levB) (hs : W.s = 1) (T : LocLat G Qp LL O) (hTc : IsCrys PD T.ρ) (i : ZMod n)
    (ζ : LL) (hζ : ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) (z : ↥(W.N T)) (m : ℕ)
    (hz : W.q ^ m • W.φD T (z : W.DD T) ∈ W.N T) :
    levB T i ζ ⟨W.q ^ m • W.φD T (z : W.DD T), hz⟩ =
      smulS (W.lev i ζ (W.q ^ m)) (resc (PD.p : LL)
        (fun k => Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V) (levB T (i - 1) (ζ ^ PD.p) z k))) := by
  have hQ : W.Q = W.q := by
    first
    | exact Formalism.MainNotions.LiftingTheory.wmap_Q_one W hs
    | exact Formalism.MainNotions.LiftingTheory.lifta_Q_eq W hs
    | exact Formalism.MainNotions.N.Pv.LocalLengthBound.Q_eq_q hs
  have hx : W.Q ^ m • W.φD T (z : W.DD T) ∈ W.N T := by rw [hQ]; exact hz
  have h1 : (⟨W.q ^ m • W.φD T (z : W.DD T), hz⟩ : ↥(W.N T)) = ⟨W.Q ^ m • W.φD T (z : W.DD T), hx⟩ :=
    Subtype.ext (show W.q ^ m • W.φD T (z : W.DD T) = W.Q ^ m • W.φD T (z : W.DD T) by rw [hQ])
  funext k
  have key := Ti.hφ T hTc i ζ hζ z m hx k
  rw [h1, key, hQ]
  rfl
end Formalism.MainNotions.UnusedSlot80.LevE
