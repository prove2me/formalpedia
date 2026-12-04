-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.SumParam.wdMat_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:59.397018+00:00
-- url     : https://prove2.me/submissions/3273e22c-8af2-49e1-883c-8b5dd76be478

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
theorem _root_.solution {t : Ine (F := E) A →* Multiplicative ℤ_[l]} {φ : Weil h} (hφ : deg φ = 1)
    {ρ : G E Ω →* GL (Fin a) (Qbar l)} {ρ' : G E Ω →* GL (Fin b) (Qbar l)}
    {N : Matrix (Fin a) (Fin a) (Qbar l)} {N' : Matrix (Fin b) (Fin b) (Qbar l)}
    (h1 : IsNilpotent N) (h1' : IsNilpotent N') (g : Weil h) :
    wdMat t hφ (Formalism.MainNotions.SumRepresentations.At.sumRep ρ ρ') (blk _ a b (N, N')) g =
      blk _ a b (wdMat t hφ ρ N g, wdMat t hφ ρ' N' g) := by
  have hp := isNilpotent_pair h1 h1'
  rw [wdMat, wdMat, wdMat, coe_sumRep, ← blk_smul, ← map_exp (hp.smul _), ← map_mul, Prod.smul_mk,
    exp_pair (h1.smul _) (h1'.smul _)]
  rfl
end GlobalTheory.WeilDeligne.SumParam
