-- Prove2me | solution 1 for GlobalTheory.TamUnf.stab_open_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:11:39.839318+00:00
-- url     : https://prove2.me/submissions/ecfdd56c-e297-4f1d-b24d-f67cc67d1601

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_89.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicRealizationStatement
import Definitions.hex_5b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfAdjointLevelMatrixStatement
import Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSpecialUnitaryMemStatement
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSpecialUnitaryStatement
import Definitions.hex_f3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHatStatement
import Definitions.hex_cd.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryTamagawaMeasure
import Theorems.hex_ff.hex_21.Thm_GlobalTheory_Mem_Vol_StabGroup_exists_compact_open_stab
import Theorems.hex_63.hex_f8.Thm_GlobalTheory_TamUnf_mem_finSU
import Theorems.hex_6c.hex_10.Thm_GlobalTheory_VolPairExists_continuous_mat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal Pointwise
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamUnf
open scoped GlobalTheory.GaugeEx
namespace GlobalTheory.TamUnf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (Λ : Submodule (𝓞 E) (Fin r → E)), Λ.FG → Submodule.span E (Λ : Set (Fin r → E)) = ⊤ →
    IsOpen {k : finSU (IsCMField.complexConj E).toAlgHom Gᵀ | GlobalTheory.Mem.Vol.StabHat (maximalRealSubfield E) (Λ : Set (Fin r → E))
      ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ k.1 :
        GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
        Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E))} ∧
    IsCompact {k : finSU (IsCMField.complexConj E).toAlgHom Gᵀ | GlobalTheory.Mem.Vol.StabHat (maximalRealSubfield E) (Λ : Set (Fin r → E))
      ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ k.1 :
        GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
        Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E))} := by
  intro E _ _ _ r G Λ hfg hsp
  obtain ⟨K, hK, hKo, hKc⟩ := GlobalTheory.Mem.Vol.StabGroup.exists_compact_open_stab (maximalRealSubfield E) E
    (IsCMField.complexConj E).toAlgHom r Gᵀ Λ hfg hsp
  have hset : {k : finSU (IsCMField.complexConj E).toAlgHom Gᵀ | GlobalTheory.Mem.Vol.StabHat (maximalRealSubfield E)
      (Λ : Set (Fin r → E))
      ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ k.1 :
        GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
        Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E))} =
      Subtype.val ⁻¹' (K : Set (HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ)) := by
    ext k; exact (hK k.1).symm
  rw [hset]
  refine ⟨hKo.preimage continuous_subtype_val, ?_⟩
  have hcl : IsClosed ((finSU (IsCMField.complexConj E).toAlgHom Gᵀ : Subgroup _) :
      Set (HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ)) := by
    have : ((finSU (IsCMField.complexConj E).toAlgHom Gᵀ : Subgroup _) :
        Set (HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ)) =
        (fun g => ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ g :
          GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
          Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)).det) ⁻¹' {1} := by
      ext g; exact mem_finSU
    rw [this]
    exact isClosed_singleton.preimage (GlobalTheory.GaugeEx.continuous_mat _ _ _).matrix_det
  exact hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hKc
end GlobalTheory.TamUnf
