-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.SumParam.isMonodromy_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:55.098693+00:00
-- url     : https://prove2.me/submissions/beadc2d8-79f7-4b5c-9cfc-2e5274e3feb5

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_52.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamOfLadicRepSumRepAwayFromLHost
import Theorems.hex_88.hex_dd.Thm_GlobalTheory_WeilDeligne_SumParam_blk_smul
import Theorems.hex_ca.hex_8c.Thm_GlobalTheory_WeilDeligne_SumParam_coe_sumRep
import Theorems.hex_8f.hex_8a.Thm_GlobalTheory_WeilDeligne_SumParam_isNilpotent_pair
import Theorems.hex_ab.hex_83.Thm_GlobalTheory_WeilDeligne_SumParam_exp_pair
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.SumParam
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {a b : ℕ}
namespace GlobalTheory.WeilDeligne.SumParam
theorem _root_.solution {t : Ine (F := E) A →* Multiplicative ℤ_[l]}
    {ρ : G E Ω →* GL (Fin a) (Qbar l)} {ρ' : G E Ω →* GL (Fin b) (Qbar l)}
    {N : Matrix (Fin a) (Fin a) (Qbar l)} {N' : Matrix (Fin b) (Fin b) (Qbar l)}
    (hN : IsMonodromy t ρ N) (hN' : IsMonodromy t ρ' N') :
    IsMonodromy t (Formalism.MainNotions.SumRepresentations.At.sumRep ρ ρ') (blk _ a b (N, N')) := by
  obtain ⟨h1, U, hU, H⟩ := hN
  obtain ⟨h1', U', hU', H'⟩ := hN'
  have hp := isNilpotent_pair h1 h1'
  refine ⟨hp.map _, U ⊓ U', hU.inter hU', fun σ hσ => ?_⟩
  rw [coe_sumRep, H σ hσ.1, H' σ hσ.2, ← blk_smul, ← map_exp (hp.smul _), Prod.smul_mk,
    exp_pair (h1.smul _) (h1'.smul _)]
end GlobalTheory.WeilDeligne.SumParam
