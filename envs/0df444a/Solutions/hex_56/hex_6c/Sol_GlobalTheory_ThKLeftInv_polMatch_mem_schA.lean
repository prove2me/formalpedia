-- Prove2me | solution 1 for GlobalTheory.ThKLeftInv.polMatch_mem_schA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:35:30.294487+00:00
-- url     : https://prove2.me/submissions/8220f02e-07af-4c20-98a2-29cbea2bc226

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_7c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicTheta
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_TensUniq_pure_mem_schA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThKLeftInv
namespace GlobalTheory.ThKLeftInv
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
    (hT : IsTriple B G X om om') {R : RealMaps F a a'} {Rf : FinMaps F a a'} {Φ Φ'} (hm : PolMatch B G X R Rf Φ Φ') :
    Φ ∈ schA F (Fin a × Fin (a + a')) ∧ Φ' ∈ schA F (Fin a' × Fin (a + a')) := by
  obtain ⟨T, -, m, m', f, φ, f', φ', hf, hf', rfl, rfl, -⟩ := hm
  refine ⟨Submodule.sum_mem _ fun i _ => ?_, Submodule.sum_mem _ fun j _ => ?_⟩
  · refine GlobalTheory.TensUniq.pure_mem_schA (f i) (φ i) (hf i).2.1 ?_
    filter_upwards [hT.geo.hM.std, (T.finite_toSet.compl_mem_cofinite : (↑T : Set (Pl F))ᶜ ∈ cofinite)] with v hv hvT
    rw [(hf i).2.2 v hvT, hv]
  · refine GlobalTheory.TensUniq.pure_mem_schA (f' j) (φ' j) (hf' j).2.1 ?_
    filter_upwards [hT.geo.hM'.std, (T.finite_toSet.compl_mem_cofinite : (↑T : Set (Pl F))ᶜ ∈ cofinite)] with v hv hvT
    rw [(hf' j).2.2 v hvT, hv]
end GlobalTheory.ThKLeftInv
