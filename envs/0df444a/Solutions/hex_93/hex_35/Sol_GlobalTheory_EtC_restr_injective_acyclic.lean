-- Prove2me | solution 1 for GlobalTheory.EtC.restr_injective_acyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:06:45.855128+00:00
-- url     : https://prove2.me/submissions/06cf9f31-62d5-4157-887f-e8b38186569c

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
import Definitions.hex_c9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoHypercohomologyBijectiveStatement
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheafStatement
import Definitions.hex_67.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonEtaleHypercohomologyOfRetractStatement
import Definitions.hex_1b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafRetractOfCoinducedStatement
import Definitions.hex_47.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleInjectiveHomFreeEtaleSheafInjectiveStatement
import Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolutionStatement
import Definitions.hex_20.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoinducedSheafInjectiveResolutionFreeExactStatement
import Definitions.hex_f9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsInjectiveSheafAcyclic
import Theorems.hex_a7.hex_ea.Thm_GlobalTheory_T_etaleHypercohomology_iso_of_injective_resolution
import Theorems.hex_8f.hex_06.Thm_GlobalTheory_T_exists_coinducedSheaf_injectiveResolution_freeExact
import Theorems.hex_b7.hex_53.Thm_GlobalTheory_T_exists_natural_homotopyEquiv_chains_constant_presheaf
import Theorems.hex_67.hex_f3.Thm_GlobalTheory_T_injective_etaleSheaf_retract_of_coinduced
import Theorems.hex_de.hex_56.Thm_GlobalTheory_T_moduleInjective_hom_free_etaleSheaf_injective
import Theorems.hex_6b.hex_92.Thm_GlobalTheory_T_quasiIso_hypercohomology_bijective
import Theorems.hex_9d.hex_bf.Thm_GlobalTheory_T_subsingleton_etaleHypercohomology_of_retract


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (I : Shv S) [Injective I]
    (P : PSh) (n : ℤ), 0 < n → Subsingleton (H R (disc.obj P) ((restr φ).obj I) n) := by
  intro R S _ _ φ I _ P n hn
  obtain ⟨J, hJ, i, r, hir⟩ := GlobalTheory.T.injective_etaleSheaf_retract_of_coinduced R S φ I
  obtain ⟨C, ε, hC0, hCi, hqi, hCz⟩ := GlobalTheory.T.exists_coinducedSheaf_injectiveResolution_freeExact R S φ J (GlobalTheory.T.moduleInjective_hom_free_etaleSheaf_injective R J)
  have h1 : Subsingleton (HK R (sgl ((free R).obj P)) ((restr φ).obj ((coind φ).obj J)) n) := by
    obtain ⟨e⟩ := GlobalTheory.T.etaleHypercohomology_iso_of_injective_resolution R _ C ε hC0 hCi hqi (sgl ((free R).obj P)) n
    have := hCz P n hn
    exact e.injective.subsingleton
  have h2 : Subsingleton (HK R (sgl ((free R).obj P)) ((restr φ).obj I) n) :=
    GlobalTheory.T.subsingleton_etaleHypercohomology_of_retract R _ _ ((restr φ).map i) ((restr φ).map r)
      (by rw [← Functor.map_comp, hir]; exact (restr φ).map_id I) _ n h1
  obtain ⟨e, -, -⟩ := GlobalTheory.T.exists_natural_homotopyEquiv_chains_constant_presheaf R
  exact (GlobalTheory.T.quasiIso_hypercohomology_bijective R (e P).hom ((restr φ).obj I) n).1.subsingleton
end GlobalTheory.EtC
