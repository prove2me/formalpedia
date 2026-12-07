-- Prove2me | solution 1 for GlobalTheory.ConeSmallCT.exists_isReps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:25:53.635254+00:00
-- url     : https://prove2.me/submissions/3072710b-543e-47f0-880a-960d834ab062

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallCTReps
namespace GlobalTheory.ConeSmallCT
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (x : Fin n → E), ∃ T : Set (UA σ J), GlobalTheory.ConeSmallCT.IsReps T x := by
  intro F E _ _ _ _ _ σ n J x
  let S := setoidRat (σ := σ) (J := J) (incV F x)
  refine ⟨Set.range (fun q : Quotient S => (q.out : UA σ J)), ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact q.out.2
  · intro γ hγ
    let g : ratU σ J := ⟨γ, hγ⟩
    refine ⟨((⟦g⟧ : Quotient S).out : UA σ J), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
    · have h : S.r (⟦g⟧ : Quotient S).out g := Quotient.mk_out (s := S) g
      exact rel_symm _ h
    · rintro t ⟨⟨q, rfl⟩, ht⟩
      have h1 : S.r g q.out := ht
      have h2 : S.r q.out (⟦g⟧ : Quotient S).out := rel_trans _ (rel_symm _ h1) (rel_symm _ (Quotient.mk_out (s := S) g))
      have : q = ⟦g⟧ := Quotient.out_equiv_out.mp h2
      rw [this]
end GlobalTheory.ConeSmallCT
