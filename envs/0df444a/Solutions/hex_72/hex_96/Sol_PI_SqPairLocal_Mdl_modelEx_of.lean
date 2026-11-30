-- Prove2me | solution 1 for PI.SqPairLocal.Mdl.modelEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:38:56.183635+00:00
-- url     : https://prove2.me/submissions/b5e974b3-606c-401b-b711-6b3e5f0f1e3c

import Definitions.hex_d7.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_PowerSeriesExpansionImageDenseWithDenominator
import Definitions.hex_b6.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal
import Theorems.hex_0a.hex_ed.Thm_PI_SqPairLocal_Mdl_intVal_unif
import Theorems.hex_6b.hex_a3.Thm_PI_SqPairLocal_Mdl_coe_j
import Theorems.hex_2f.hex_70.Thm_PI_SqPairLocal_Mdl_v_j
import Theorems.hex_dc.hex_1e.Thm_PI_SqPairLocal_Mdl_detect_ideal
import Theorems.hex_61.hex_c3.Thm_PI_SqPairLocal_Mdl_sigO_sigO
import Theorems.hex_1d.hex_dd.Thm_PI_SqPairLocal_Mdl_j_cj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_aa.hex_07.Thm_PI_SqPairLocal_Mdl_powerSeries_expansion_image_dense_with_denominator
import Theorems.hex_ef.hex_dc.Thm_PI_SqPairLocal_mem_fixSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum WithZero IsLocalRing Topology Filter
open PI PI.SqPairLocal PI.SqPairLocal.Mdl
open PI.SqPairLocal Formalism.BasicNotions.Examples₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] (v : HeightOneSpectrum (𝓞 E))
namespace PI.SqPairLocal.Mdl
theorem _root_.solution (hF : FixedDVR) (hU : RealUnif) : ModelEx := by
  intro E _ _ _ hE Q hQ hcj
  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField E)
  let v : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ.isPrime, hQ0⟩
  have hv : v.asIdeal.comap (cj E) = v.asIdeal := hcj
  obtain ⟨ϖ, hϖc, hϖQ, hϖ2⟩ := hU E hE Q hQ hcj
  have : v.asIdeal.IsMaximal := hQ
  have : Finite (ResidueField (v.adicCompletionIntegers E)) := adicInt_residue_finite (K := E) v
  have hval : Valued.v ((algebraMap (𝓞 E) (v.adicCompletionIntegers E) ϖ :
      v.adicCompletionIntegers E) : v.adicCompletion E) = exp (-1 : ℤ) := by
    rw [v_j, intVal_unif v hϖQ hϖ2]
  have hirr : Irreducible (algebraMap (𝓞 E) (v.adicCompletionIntegers E) ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (adicInt_max_eq_span v _ hval)
  have hσϖ : sigO v hv (algebraMap (𝓞 E) (v.adicCompletionIntegers E) ϖ) =
      algebraMap (𝓞 E) (v.adicCompletionIntegers E) ϖ := by
    rw [← j_cj v hv, hϖc]
  obtain ⟨hd, hh, hf, hirr0⟩ := hF _ (sigO v hv) (sigO_sigO v hv) _ hirr hσϖ
  have hmem : algebraMap (𝓞 E) (v.adicCompletionIntegers E) ϖ ∈ fixSub (sigO v hv) := hσϖ
  obtain ⟨θ, t, ht, hθt⟩ := hE.2.2 Q hQ
  have hθ : cj E θ = t := RingOfIntegers.ext (by rw [cj_coe]; exact ht.symm)
  exact ⟨{
    R := v.adicCompletionIntegers E
    σ := sigO v hv
    σσ := sigO_sigO v hv
    R₀ := fixSub (sigO v hv)
    mem₀ := mem_fixSub _
    dvr := hd
    hens := hh
    fin := hf
    unram := ⟨algebraMap (𝓞 E) (v.adicCompletionIntegers E) θ, by
      rw [← j_cj v hv, ← map_sub, hθ]
      exact adicInt_isUnit_of_not_mem v _ hθt⟩
    j := algebraMap (𝓞 E) (v.adicCompletionIntegers E)
    j_cj := j_cj v hv
    ϖ := ϖ
    ϖ_cj := hϖc
    ϖ_Q := hϖQ
    ϖ_mem := hmem
    ϖ_irr := hirr0 hmem
    unit_of := fun s hs => adicInt_isUnit_of_not_mem v s hs
    dense := by
      intro x K
      obtain ⟨y, hy⟩ := powerSeries_expansion_image_dense_with_denominator v x x.2 K
      have hle : Valued.v ((x - algebraMap (𝓞 E) (v.adicCompletionIntegers E) y :
          v.adicCompletionIntegers E) : v.adicCompletion E) ≤
          Valued.v (((algebraMap (𝓞 E) (v.adicCompletionIntegers E) ϖ) ^ K :
          v.adicCompletionIntegers E) : v.adicCompletion E) := by
        rw [SubmonoidClass.coe_pow, map_pow, hval, ← exp_nsmul, AddSubgroupClass.coe_sub, coe_j,
          Valuation.map_sub_swap]
        refine le_of_lt (lt_of_lt_of_eq hy ?_)
        congr 1; simp
      obtain ⟨z, hz⟩ := (adicInt_dvd_iff v _ _).2 hle
      exact ⟨y, z, hz⟩
    detect := by
      intro x K ⟨z, hz⟩
      have h1 : v.intValuation x ≤ exp (-(K : ℤ)) := by
        rw [← v_j, hz, MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, hval]
        calc exp (-1 : ℤ) ^ K * Valued.v (z : v.adicCompletion E)
            ≤ exp (-1 : ℤ) ^ K * 1 := by gcongr; exact z.2
          _ = exp (-(K : ℤ)) := by rw [mul_one, ← exp_nsmul]; congr 1; simp
      have : Q.IsPrime := hQ.isPrime
      exact detect_ideal hϖQ hϖ2 x K ((intValuation_le_pow_iff_mem v x K).1 h1) }⟩
end PI.SqPairLocal.Mdl
