-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.sub_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:52:51.978315+00:00
-- url     : https://prove2.me/submissions/1144193d-13e8-45a6-bbf3-5eada0f02ac4

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_00.hex_49.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColAssembly
import Theorems.hex_f0.hex_bf.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ColAsm_len_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
open Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm
open Formalism.WachCohomologyFacts.PLenBound
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
namespace Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] [Module.Free O M] [Module.Finite O M]
    (a : O) (e : ℕ) (F P : Submodule O M) (hF : ∀ x ∈ F, a ^ e • x ∈ P) :
    Module.length O (↥F ⧸ P.comap F.subtype) ≤
      ((Module.finrank O M * e : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by
  classical
  obtain ⟨n, bF⟩ := Submodule.basisOfPid (Module.Free.chooseBasis O M) F
  let s : Finset M := Finset.univ.image (fun i => (bF i : M))
  have hcard : s.card ≤ Module.finrank O M := by
    calc s.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
      _ = Module.finrank O F := (Module.finrank_eq_card_basis bF).trans (by simp) |>.symm
      _ ≤ Module.finrank O M := Submodule.finrank_le F
  have hspan : Submodule.span O (s : Set M) ⊔ ⊥ = F := by
    rw [sup_bot_eq]
    have hs : (s : Set M) = F.subtype '' Set.range bF := by
      ext x; simp [s]
    rw [hs, Submodule.span_image, bF.span_eq, Submodule.map_top, Submodule.range_subtype]
  have h := len_bound a (Module.finrank O M) e F ⊥ P s hcard hspan bot_le hF
  calc _ ≤ _ := h
    _ = _ := by push_cast; ring
end Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm
