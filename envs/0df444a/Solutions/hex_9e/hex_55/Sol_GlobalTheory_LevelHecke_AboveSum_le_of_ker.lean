-- Prove2me | solution 1 for GlobalTheory.LevelHecke.AboveSum.le_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:19:58.027054+00:00
-- url     : https://prove2.me/submissions/77211122-8411-45dc-8f1d-f286ff0f731f

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumPairsAboveEqAffineHyperplane
import Theorems.hex_b0.hex_6c.Thm_GlobalTheory_LevelHecke_AboveSum_mem_of_one
import Theorems.hex_7d.hex_fb.Thm_GlobalTheory_LevelHecke_AboveSum_sub_mem_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.AboveSum
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
namespace GlobalTheory.LevelHecke.AboveSum
theorem _root_.solution {res : R →+* k} (hres : Function.Surjective res) {q q' : Pr R V k} {Λ : Submodule R V}
    (h : q.Ok res) (hk : q.IsKer Λ) (h' : q'.Ok res) (hk' : q'.IsKer Λ) {e e' : V} (he : q.f e = 1)
    (he' : q'.f e' = 1) (hd : e - e' ∈ Λ) {y : V} (hy : y ∈ q.L) : y ∈ q'.L ∧ q'.f y = q.f y := by
  obtain ⟨a, ha⟩ := hres (q.f y)
  have h1 := sub_mem_ker h hk he hy ha
  have h2 := (hk' _).1 (Λ.add_mem h1 (Λ.smul_mem a hd))
  have h3 := mem_of_one h' he'
  have e0 : y = (y + (-a) • e + a • (e - e')) + a • e' := by
    rw [smul_sub, neg_smul]; abel
  have h4 := q'.L.smul_mem a h3
  constructor
  · rw [e0]; exact q'.L.add_mem h2.1 h4
  · have h5 := h'.add _ h2.1 _ h4
    rw [← e0, h2.2, h'.smul _ _ h3, he', ha] at h5
    rw [h5]; ring
end GlobalTheory.LevelHecke.AboveSum
