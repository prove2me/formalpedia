-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.repVV_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:46:09.745793+00:00
-- url     : https://prove2.me/submissions/f53dc211-d31b-4ab8-95dd-3d6d41555e96

import Definitions.hex_62.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoprimeFrobeniusUniformizerPowers
import Definitions.hex_81.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_HorTrUnique
import Theorems.hex_4e.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_LevC_horTr_scale
import Theorems.hex_4a.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_LevC_horTr_unique
import Theorems.hex_74.hex_6e.Thm_Formalism_MainNotions_UnusedSlot80_LevC_repVV_iff
import Theorems.hex_51.hex_37.Thm_Formalism_MainNotions_UnusedSlot80_LevC_rv_up
import Theorems.hex_b7.hex_82.Thm_Formalism_MainNotions_UnusedSlot80_LevC_rv_add
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (hinj : Function.Injective (algebraMap O LL)) (T : LocLat G Qp LL O) (c' : ZMod n)
    (e M : ℕ) (Λ : LetA O n) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
    (x y : W.DD T) (f g : Fin d → W.EE) (hx : RepVV W T c' e M Λ b sol x f)
    (hy : RepVV W T c' e M Λ b sol y g) : RepVV W T c' e M Λ b sol (x + y) (f + g) := by
  rw [repVV_iff] at hx hy ⊢
  obtain ⟨κ₁, H₁, hH₁, hR₁⟩ := hx
  obtain ⟨κ₂, H₂, hH₂, hR₂⟩ := hy
  have h1 := rv_up W T c' e Λ κ₁ κ₂ H₁ x f hR₁
  have h2 := rv_up W T c' e Λ κ₂ κ₁ H₂ y g hR₂
  have hH : ∀ k, lA W ^ κ₂ • H₁ k = lA W ^ κ₁ • H₂ k := fun k =>
    horTr_unique W hinj T b sol M _ k (horTr_scale W T b sol M κ₁ κ₂ k (hH₁ k))
      (by rw [add_comm]; exact horTr_scale W T b sol M κ₂ κ₁ k (hH₂ k))
  rw [show (fun k => lA W ^ κ₁ • H₂ k) = fun k => lA W ^ κ₂ • H₁ k from funext fun k => (hH k).symm,
    add_comm κ₂ κ₁] at h2
  exact ⟨κ₁ + κ₂, _, fun k => horTr_scale W T b sol M κ₁ κ₂ k (hH₁ k), rv_add W T c' e Λ _ _ x y f g h1 h2⟩
end Formalism.MainNotions.UnusedSlot80.LevC
