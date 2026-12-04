-- Prove2me | solution 1 for Formalism.L2.Col.HPsym_eq_unipSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:45:49.118966+00:00
-- url     : https://prove2.me/submissions/cc6c730a-c082-4dae-909f-78bb8a41ad80

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {κ : Type} [CommRing κ] {K : Type} [Field K]
namespace Formalism.L2.Col
theorem _root_.solution (r k rS : ℕ) : HPsym κ r k rS = Formalism.L2.DIV.unipSym κ r rS k := by
  ext M
  show ((_ ∧ _) ∧ _) ↔ ((_ ∧ _) ∧ _)
  have e1 : (M : Matrix (Fin r) (Fin r) κ).BlockTriangular (fun i => fine r [] i.val) ↔
      (M : Matrix (Fin r) (Fin r) κ).BlockTriangular (fun i => i.val) := by
    have : (fun i : Fin r => fine r [] i.val) = (fun i => i.val) := funext fun i => fine_self_lt i.2
    rw [this]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨e1.mp h1, fun i => h2 i i.2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨e1.mpr h1, fun i _ => h2 i⟩, h3⟩
end Formalism.L2.Col
