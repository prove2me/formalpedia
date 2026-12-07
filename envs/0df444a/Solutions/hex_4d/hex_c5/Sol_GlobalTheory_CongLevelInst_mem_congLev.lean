-- Prove2me | solution 1 for GlobalTheory.CongLevelInst.mem_congLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:32:25.490074+00:00
-- url     : https://prove2.me/submissions/a4afdd7b-789c-45fb-873d-70785e24bfec

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_98.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalCongruenceMemLatticeCongruenceLevel
import Theorems.hex_61.hex_30.Thm_GlobalTheory_CongLevelInst_mem_hatL_iff
import Theorems.hex_de.hex_2f.Thm_GlobalTheory_CongLevelInst_natCast_smul_mem_hatL
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_cf.hex_da.Thm_GlobalTheory_FunObj_natCast_smul_mem_hatL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CongLevelInst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.CongLevelInst
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (J : Matrix (Fin n) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E)) (g : ℕ)
    (k : GL (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F)) (hU : k ∈ Formalism.UG.UPts hc.sig J (Formalism.MainNotions.S.Af F))
    (hs : k ∈ Formalism.UG.stabGL (Formalism.MainNotions.S.lamAf (F := F) Λ))
    (hd : ∀ y ∈ Formalism.MainNotions.S.lamAf (F := F) Λ, ∃ z ∈ Formalism.MainNotions.S.lamAf (F := F) Λ,
      ((k : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F)) - 1) *ᵥ y = (g : E ⊗[F] Formalism.MainNotions.S.Af F) • z) :
    k ∈ congLev hc J Λ (Ideal.span {((g : ℕ) : 𝓞 E)}) := by
  refine ⟨hU, ?_, ?_⟩
  · intro x
    rw [mem_hatL_iff, mem_hatL_iff]
    exact hs x
  · intro x hx
    obtain ⟨z, hz, e⟩ := hd x ((mem_hatL_iff Λ x).1 hx)
    have e2 : (k : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F)) *ᵥ x - x = (g : E ⊗[F] Formalism.MainNotions.S.Af F) • z := by
      rw [← e, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [e2]
    exact natCast_smul_mem_hatL Λ g z ((mem_hatL_iff Λ z).2 hz)
end GlobalTheory.CongLevelInst
