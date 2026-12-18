-- Prove2me | solution 1 for GlobalTheory.ThetaFacMain.mem_polData_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T05:36:09.502082+00:00
-- url     : https://prove2.me/submissions/15369240-c33e-405b-b53f-60c425df31bd

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedRestrictionStatement
import Definitions.hex_35.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedIntegralStatement
import Definitions.hex_3e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedConstantStatement
import Definitions.hex_06.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedEigenStatement
import Definitions.hex_d9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorization
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacMain
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {R : RealMaps F a a'} {Rf : FinMaps F a a'}
namespace GlobalTheory.ThetaFacMain
theorem _root_.solution {Φ Φ'} (h : PolMatch B G X R Rf Φ Φ') : Φ ∈ PolData B G.M := by
  obtain ⟨T, -, m, m', f, φ, f', φ', hf, -, rfl, -, -⟩ := h
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨f i, (hf i).1, φ i, (hf i).2.1, ?_, rfl⟩
  exact Filter.eventually_cofinite.2 (T.finite_toSet.subset fun v hv => by_contra fun h => hv ((hf i).2.2 v h))
end GlobalTheory.ThetaFacMain
