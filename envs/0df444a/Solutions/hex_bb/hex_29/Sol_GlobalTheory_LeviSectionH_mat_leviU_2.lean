-- Prove2me | solution 2 for GlobalTheory.LeviSectionH.mat_leviU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:49.657485+00:00
-- url     : https://prove2.me/submissions/1b2a2430-1fbb-45f7-88c7-5df6c1c51709

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.LeviSectionH
open Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {x y : Fin n → E} (hσ : ∀ e, σ (σ e) = e) (hJ : ∀ i j, σ (J j i) = J i j)
  (hxx : form σ J x x = 0) (hyy : form σ J y y = 0) (hxy : form σ J x y = 1)
include hσ hJ hxx hyy hxy
theorem solution (t : (AE F E)ˣ) : mat (leviU x y hσ hJ hxx hyy hxy t) = levU σ J x y t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
