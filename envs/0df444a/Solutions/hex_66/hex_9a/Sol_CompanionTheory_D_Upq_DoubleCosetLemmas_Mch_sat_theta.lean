-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.sat_theta
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:29:58.056489+00:00
-- url     : https://prove2.me/submissions/b0c02c7c-576b-47f6-a1d9-a1325c23f03d

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_ba.hex_7a.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_dosetInd_inv
import Theorems.hex_95.hex_92.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_heckeVec_theta
import Theorems.hex_9d.hex_11.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_theta_mem
import Theorems.hex_d7.hex_bf.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_theta_tor
import Theorems.hex_ad.hex_31.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_ne_zero_of_isUnifV
import Theorems.hex_4e.hex_46.Thm_GlobalTheory_LFun_mem_fixed_comp_symm
import Theorems.hex_64.hex_cf.Thm_GlobalTheory_T_satake_vector_iff_inverse_doubleCosets
import Theorems.hex_29.hex_9d.Thm_GlobalTheory_WeylGL_Tj_eq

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
    {ρ : Representation ℂ (GL (Fin m) (Cv v)) V} {x : V} {B : Multiset ℂˣ}
    (hx : IsSatVecGL v ρ x B) :
    IsSatVecGL v (ρ.comp (theta m).symm.toMonoidHom) x (B.map (·⁻¹)) := by
  refine ⟨hx.1, (mem_fixed_comp_symm (theta m) theta_mem).2 hx.2.1, by simpa using hx.2.2.1,
    fun ϖ hu j hj => ?_⟩
  have h0 := ne_zero_of_isUnifV hu
  have := (GlobalTheory.T.satake_vector_iff_inverse_doubleCosets K v m V ρ x B hx.1 hx.2.1 hx.2.2.1).1 hx ϖ hu j hj
  rw [Tj_eq h0, dosetInd_inv] at this
  rw [Tj_eq h0, heckeVec_theta hx.2.1, theta_tor, this]
