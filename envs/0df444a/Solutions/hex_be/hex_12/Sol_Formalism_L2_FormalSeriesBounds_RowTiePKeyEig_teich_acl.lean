-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.teich_acl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:00:43.008468+00:00
-- url     : https://prove2.me/submissions/bbfdee90-1358-4691-8d22-e1a734067cda

import Definitions.hex_5f.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigB
import Definitions.hex_d8.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigC
import Theorems.hex_3f.hex_99.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_add_mem
import Theorems.hex_bd.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_closed_mem
import Theorems.hex_d6.hex_72.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_comm_mem
import Theorems.hex_84.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_int_mem
import Theorems.hex_0d.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_mul_mem
import Theorems.hex_bd.hex_23.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_neg_mem
import Theorems.hex_e8.hex_d0.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_star_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj GmExArith
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
theorem _root_.solution (hT : TeichSt)
    (hc : ∀ s : ℕ → C, (∀ n : ℕ, V.Ge n (s (n + 1) - s n)) → ∃ x, ∀ n : ℕ, V.Ge n (x - s n)) (hd : d ≠ 0)
    {B : Matrix (Fin n) (Fin n) C} (hB : B ∈ Acl K) :
    ∃ τ ∈ Acl K, τ ^ V.l ^ d = τ ∧ ((V.l : C)⁻¹) • (B - τ) ∈ Acl K :=
  hT C V hc n d hd (Acl K) (fun _ ha _ hb => add_mem K ha hb) (fun _ ha => neg_mem K ha)
    (fun _ ha _ hb => mul_mem K ha hb) (fun _ ha _ hb => comm_mem K ha hb) (fun _ ha => int_mem K ha)
    (fun _ _ hs h => closed_mem K hs h) (fun _ ha => star_mem K ha) B hB
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
