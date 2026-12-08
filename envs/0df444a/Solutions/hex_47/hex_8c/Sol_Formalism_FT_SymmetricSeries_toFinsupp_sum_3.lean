-- Prove2me | solution 3 for Formalism.FT.SymmetricSeries.toFinsupp_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:37.549252+00:00
-- url     : https://prove2.me/submissions/04eeffbd-5d78-4188-8c56-84cf24b63347

import Definitions.hex_85.hex_3d.Def_Formalism_ArtinHasse_Statement
import Definitions.hex_9f.hex_7b.Def_Formalism_ArtinHasse_ArtinHasseProofs_SymmSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.FT Formalism.FT.SymmetricSeries
variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
theorem solution (s : Multiset σ) : ∑ i, Multiset.toFinsupp s i = Multiset.card s := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Multiset.toFinsupp; try unfold Multiset.card; first | rfl | omega | ring | norm_num | simp_all | grind)
