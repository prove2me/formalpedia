-- Prove2me | solution 1 for GlobalTheory.MemN.exists_nAut_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:27:30.958632+00:00
-- url     : https://prove2.me/submissions/68520da3-9b49-4c6a-a197-1011454e2972

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_df.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicUnipotentLabels
import Theorems.hex_c7.hex_b0.Thm_GlobalTheory_Mem_GaloisStage_exists_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN
namespace GlobalTheory.MemN
theorem _root_.solution (B : Base) (C : Cols B) (W : RowsRest B C) (nd : NData B.R B.host W.what₂)
    (h : IsEmpty nd.Loc) : ∃ A : NAut nd, (∀ k w (p : A.LP w), A.items₂ k w p = (X - 1) ^ A.lpDim p) ∧
      ∀ w (p : A.LP w) σ, A.inePol p σ = (X - 1) ^ A.lpDim p := by
  choose pl h1 h2 h3 using fun k => GaloisStage.exists_places B.host (B.host.g_prime k) (nd.g_split k)
  let e : ∀ k, nd.PlG k ≃ Fin B.R.f := fun k => Fintype.equivFinOfCardEq (nd.card_PlG k)
  exact ⟨GaloisStage.nAut nd (fun k v => pl k (e k v)) (fun k v => h1 k _)
    (fun k => (h2 k).comp (e k).injective) (fun k v v' => h3 k _ _), fun _ _ _ => rfl, fun _ _ _ => rfl⟩
end GlobalTheory.MemN
