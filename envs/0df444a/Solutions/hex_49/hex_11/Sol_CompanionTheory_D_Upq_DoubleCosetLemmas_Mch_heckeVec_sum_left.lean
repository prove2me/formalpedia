-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.heckeVec_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:28:18.824977+00:00
-- url     : https://prove2.me/submissions/0a2b88cd-f280-44d3-b47d-ae35699f67fa

import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
import Definitions.hex_1a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GaussBinomialTwistedSumIdentityStatement
import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Theorems.hex_32.hex_e8.Thm_GlobalTheory_LFun_SatCompare_heckeVec_add_left
import Theorems.hex_51.hex_16.Thm_GlobalTheory_LFun_SatCompare_heckeVec_smul_left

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
theorem solution {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V] {J : Subgroup G}
    (hJ : IsCommensurated J) (ρ : Representation ℂ G V) (s : Finset ι) (a : ι → ℂ)
    (f : ι → G → ℂ) (hf : ∀ i, f i ∈ Hecke ℂ J) (x : V) :
    heckeVec ρ J (∑ i ∈ s, a i • f i) x = ∑ i ∈ s, a i • heckeVec ρ J (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [heckeVec]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, heckeVec_add_left hJ
      (Submodule.smul_mem _ _ (hf i))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)), heckeVec_smul_left hJ (hf i), ih]
