-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.restJP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:13:36.254356+00:00
-- url     : https://prove2.me/submissions/f1bf56b9-5243-408c-856f-a479044cdeac

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Theorems.hex_c1.hex_48.Thm_Formalism_MainNotions_TestSideWords_jointN_props
import Theorems.hex_02.hex_de.Thm_Formalism_MainNotions_TestSideWords_jointE_int
import Theorems.hex_be.hex_29.Thm_Formalism_MainNotions_TestSideWords_greedy_list

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable (D : Formalism.BasicNotions.D7) {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
  [NeZero J] [NeZero r] (K : ℕ) [NeZero K] [CharZero (KK O)] (Dt : SignedChainData p O r J)
include D
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution {n' : ℕ} (S : UniformizedDVR p O) (hR : AdmissibleDVR p n' O) (dNo : TL J Dt.nL r → ℕ)
    (y : MvPolynomial (TL J Dt.nL r × Fin K) (KK O)) :
    ∃ (ka : ZMod J → ℕ → Fin K → ℤ) (e : Module.End (KK O) (MvPolynomial (TL J Dt.nL r × Fin K) (KK O))),
      IsJProj (normE p K Dt) {fun i => ka i.1 i.2.val} e ∧ vBB (O := O) p (e y) ≤ vBB (O := O) p y ∧
      (∀ F G, fock (e F) G = fock F (e G)) ∧
      (∀ F ∈ Pol (KK O) K dNo, e F ∈ Pol (KK O) K dNo ∧
        (InBB (O := O) p F → InBB (O := O) p (((p : KK O) ^ (∑ i : Σ j, Fin (Dt.nL j + r + 1),
          N0 K * Nat.log p (2 * degIn dNo (NSet Dt.nL i.1 i.2.val) + K - 1))) • e F))) ∧
      ∀ F i, e F ∈ isoSub (normE p K Dt i) (ka i.1 i.2.val) := by
  obtain ⟨ka0, hka0⟩ := greedy_list D K Dt S (Finset.univ : Finset (NIdx Dt)).toList (Finset.nodup_toList _) y
  obtain ⟨ka, hka⟩ : ∃ ka : ZMod J → ℕ → Fin K → ℤ, ∀ i : NIdx Dt, ka i.1 i.2.val = ka0 i :=
    ⟨fun j u => if h : u < Dt.nL j + r + 1 then ka0 ⟨j, ⟨u, h⟩⟩ else 0, fun i => dif_pos i.2.isLt⟩
  have hfun : (fun i : Σ j, Fin (Dt.nL j + r + 1) => ka i.1 i.2.val) = ka0 := funext hka
  obtain ⟨h1, h2, h3, h4⟩ := jointN_props D K Dt S hR ka0
  have hj := jointE_int D K Dt S hR ka0 dNo
  refine ⟨ka, jointE (eeN D K Dt) ka0, ?_, hka0, h2, fun F hF => ⟨h3 dNo F hF, fun hB => hj F hF hB⟩, ?_⟩
  · rw [hfun]
    exact h1
  · intro F i
    rw [hka i]
    exact h4 F i
end Formalism.MainNotions.TestSideWords
