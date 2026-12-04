-- Prove2me | solution 1 for GlobalTheory.HeckeLabels.exists_div_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:03:00.54507+00:00
-- url     : https://prove2.me/submissions/dff368f1-8c3a-41e7-87d9-ab945f23537f

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_e0.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemConj
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallExistsTransfer
import Theorems.hex_0e.hex_7b.Thm_GlobalTheory_HeckeLabels_conj_mem_UJ
import Theorems.hex_9f.hex_a0.Thm_GlobalTheory_HeckeLabels_inv_frame
import Theorems.hex_40.hex_dd.Thm_GlobalTheory_HeckeLabels_divG_iff
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a6.hex_b0.Thm_GlobalTheory_PlaceComp_exists_orthonormal
import Theorems.hex_d3.hex_da.Thm_GlobalTheory_PlaceComp_locMat_mem
import Theorems.hex_d0.hex_87.Thm_GlobalTheory_SuppLocal_supp_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.HeckeLabels
open GlobalTheory.PlaceComp
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
namespace GlobalTheory.HeckeLabels
theorem _root_.solution (hc : CMData (maximalRealSubfield E) E) (V : HSpace E)
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {e f : AF (maximalRealSubfield E) ⊗[maximalRealSubfield E] E} (hf : IsIdemOf E v f) (hef : e * f = e)
    (ϖ : E) (d : ℕ → ℤ) {n : ℕ} (hn : V.rank = n) :
    (∃ g, Supp hc V f g ∧ DivG hc V e ϖ (fun i => d i.1) g) ↔
      ∃ u ∈ Formalism.UG.UJ (sigR (Fv (maximalRealSubfield E) v) hc.sig) (1 : Matrix (Fin n) (Fin n) _),
        StdDiv (ordAt E v) (evF E v (finP _ E e)) (fun i => inclR (Fv _ v) (ϖ ^ d i.1)) u.1 := by
  subst hn
  obtain ⟨h, hfr, hon⟩ := exists_orthonormal hc V v
  have he : ∀ w, w ≠ v → evF E w (finP _ E e) = 0 := fun w hw => by
    rw [← hef, map_mul, map_mul, hf.2.2 w hw, mul_zero]
  constructor
  · rintro ⟨g, -, hg⟩
    exact ⟨_, conj_mem_UJ _ hon (locMat_mem hc V v g), (divG_iff hc V he hfr ϖ _ g).1 hg⟩
  · rintro ⟨u, hu, hd⟩
    obtain ⟨g, hg, e1⟩ := (GlobalTheory.SuppLocal.supp_local _ E hc V v f hf).2.2 _ (conj_mem_UJ _ (inv_frame _ hon) hu)
    refine ⟨g, hg, (divG_iff hc V he hfr ϖ _ g).2 ?_⟩
    have : h⁻¹ * locMat hc V v g * h = u := by rw [e1]; group
    rwa [this]
end GlobalTheory.HeckeLabels
