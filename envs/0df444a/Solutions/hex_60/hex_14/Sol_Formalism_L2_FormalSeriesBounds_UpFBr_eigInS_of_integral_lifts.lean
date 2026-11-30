-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.eigInS_of_integral_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:01:49.63606+00:00
-- url     : https://prove2.me/submissions/e89b8cc3-bff6-4476-9a15-a9007976f32d

import Definitions.hex_f9.hex_51.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrSf
import Definitions.hex_5f.hex_46.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrSfI
import Theorems.hex_16.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_eig_atS
import Theorems.hex_e5.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_eigFreeSt_holds
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds CharacteristicFromRanks ValuationFitting
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
variable {C : Type} [Field C] [CharZero C] {V : VF C} {OE : Type} [CommRing OE] [StarRing OE] {dd : ℕ} {d : ℕ} [NeZero d]
  {I0 : Type} [Fintype I0]
variable {R : Type} [CommRing R] [Algebra R C]
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution {Y : FBChart C V OE dd} (p : SelfData Y d I0) (vm : Valuation C NNReal)
    (hv : vm.Integers R) (hsurj : ∀ x : C, V.Ge 0 x → ∃ r : R, algebraMap R C r = x)
    (hR : ∀ x : R, V.Ge 0 (algebraMap R C x))
    (actR : OE → Fin dd → PS R 1 dd) (hact : ∀ a i, Y.B.A.act a i = toC (actR a i))
    (emR : ZMod d → OE →+* R) (hem : ∀ a x, algebraMap R C (emR a x) = p.em a x) :
    EigInS p R actR emR := by
  have hsep : ∀ a a', emR a = emR a' → a = a' := by
    intro a a' h
    by_contra hne
    obtain ⟨x, hx⟩ := p.em_sep a a' hne
    have h1 : p.em a x = p.em a' x := by rw [← hem, ← hem, h]
    rw [h1, sub_self, AddValuation.map_zero] at hx
    simp at hx
  have key : ∀ τ : OE →+* R, ∃ (s : ℕ) (W : Fin s → Fin dd → R), IsEigBasis actR τ W ∧
      ∀ a, emR a = τ → ∃ e : Fin s ≃ {x : I0 // p.ty0 x = a},
        ∀ c i, algebraMap R C (W c i) = p.e (e c) i := by
    intro τ
    by_cases h : ∃ a, emR a = τ
    · obtain ⟨a, rfl⟩ := h
      obtain ⟨s, W, e, hb, hu⟩ := eig_atS p hv.hom_inj hsurj hR actR hact (emR a) a (hem a)
      refine ⟨s, W, hb, fun a' h' => ?_⟩
      obtain rfl := hsep a' a h'
      exact ⟨e, hu⟩
    · push_neg at h
      obtain ⟨s, W, h1, h2⟩ := eigFreeSt_holds C vm R hv dd OE (fun x => linPart (actR x)) τ
      refine ⟨s, W, ?_, fun a h' => absurd h' (h a)⟩
      unfold IsEigBasis
      exact ⟨h1, h2⟩
  choose r W hW using key
  unfold EigInS
  exact ⟨r, W, fun τ => (hW τ).1, fun a => (hW (emR a)).2 a rfl⟩
end Formalism.L2.FormalSeriesBounds.UpFBr
