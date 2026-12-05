-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.heckeVec_theta
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:27:31.857071+00:00
-- url     : https://prove2.me/submissions/d5126e23-75e1-481a-91c6-093ff043c333

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_1a.hex_a4.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_dosetInd_theta
import Theorems.hex_9d.hex_11.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_theta_mem
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_bb.hex_17.Thm_GlobalTheory_LFun_heckeVec_comp_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
theorem solution {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin m) (Cv v)) V} {x : V} (hx : x ∈ fixed ρ (KGL v m))
    (g : GL (Fin m) (Cv v)) :
    heckeVec (ρ.comp (theta m).symm.toMonoidHom) (KGL v m) (dosetInd ℂ (KGL v m) g) x =
      heckeVec ρ (KGL v m) (dosetInd ℂ (KGL v m) (theta m g)) x := by
  rw [heckeVec_comp_symm (theta m) theta_mem (Final.DosetIndMem _ (KGL v m) ℂ g).1 hx,
    dosetInd_theta]
