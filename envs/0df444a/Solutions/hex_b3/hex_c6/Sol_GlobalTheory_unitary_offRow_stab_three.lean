-- Prove2me | solution 1 for GlobalTheory.unitary_offRow_stab_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:21:00.967349+00:00
-- url     : https://prove2.me/submissions/f874c647-3588-4e4b-8497-cb150516ecba

import Mathlib
import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_dc.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLastRowDivisibleStabilizesLattices
import Theorems.hex_27.hex_90.Thm_GlobalTheory_offRow_col
import Theorems.hex_5d.hex_06.Thm_GlobalTheory_offRow_maps_L
import Theorems.hex_71.hex_7f.Thm_GlobalTheory_offRow_maps_Ker
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f3.hex_07.Thm_Formalism_L2_Col_rll_baseKer_eq
import Theorems.hex_60.hex_eb.Thm_Formalism_L2_Col_rll_baseLb_eq
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_e2.hex_29.Thm_Formalism_L2_Col_rll_maps_Sh
import Theorems.hex_cf.hex_e6.Thm_Formalism_L2_Col_rll_stab_of_maps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.DIV Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E}, BasePi ST π → ∀ (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin n) (E ⊗[F] v.adicCompletion F)), g ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (v.adicCompletion F) → ((∀ i j, (g : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) i j ∈ intV E v) ∧ ∀ j, j ≠ lastIdx n → ∃ s ∈ intV E v, (g : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) (lastIdx n) j = inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E π) * s) → ((∀ i j, ((g⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) i j ∈ intV E v) ∧ ∀ j, j ≠ lastIdx n → ∃ s ∈ intV E v, ((g⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) (lastIdx n) j = inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E π) * s) → g ∈ stabGL (Formalism.L2.Herm.locL v (baseLb E n ST)) ∧ g ∈ stabGL (baseDualV hc n ST v) ∧ g ∈ stabGL (latS (F := F) (v.adicCompletion F) (intV E v) (baseKer E n ST)) := by
  intro F E _ _ _ _ _ _ hc n _ ST π h v g hU h1 h2
  have hr1 : OffRow n (π := π) v g := h1
  have hr2 : OffRow n (π := π) v g⁻¹ := h2
  have hUi := Subgroup.inv_mem _ hU
  have hcol := offRow_col hc n v hU hr2
  have hcol' := offRow_col hc n v hUi (by rw [inv_inv]; exact hr1)
  refine ⟨?_, ?_, ?_⟩
  · rw [rll_baseLb_eq n h]
    exact rll_stab_of_maps _ g (offRow_maps_L n v h hr1) (offRow_maps_L n v h hr2)
  · rw [rll_dualV_eq hc n v h]
    exact rll_stab_of_maps _ g (rll_maps_Sh n v h hr1.1 hcol) (rll_maps_Sh n v h hr2.1 hcol')
  · rw [rll_baseKer_eq n h]
    exact rll_stab_of_maps _ g (offRow_maps_Ker n v h hr1 hcol) (offRow_maps_Ker n v h hr2 hcol')
end GlobalTheory
