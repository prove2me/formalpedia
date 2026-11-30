-- Prove2me | solution 1 for GlobalTheory.St.G.dualL_local_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:16:08.210144+00:00
-- url     : https://prove2.me/submissions/da564d32-5ea5-49ac-86ae-ef3568fd1613

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Theorems.hex_8b.hex_ca.Thm_GlobalTheory_St_G_Dual_fwd
import Theorems.hex_4c.hex_dd.Thm_GlobalTheory_St_G_Dual_isLat_dual
import Theorems.hex_c4.hex_16.Thm_GlobalTheory_St_G_Dual_bwd_loc
import Theorems.hex_c1.hex_02.Thm_GlobalTheory_St_G_Dual_prV_int
import Theorems.hex_fc.hex_b8.Thm_GlobalTheory_St_G_Dual_prV_hR
import Theorems.hex_2e.hex_d4.Thm_GlobalTheory_T_mem_adelicSpanOfLattice_iff_forall_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G
namespace GlobalTheory.St.G
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (L : Submodule (𝓞 E) (Fin n → E)), IsLat L → IsLat (dualL cm.sig J L) ∧ (∀ (v : HeightOneSpectrum (𝓞 F)) (x : Fin n → E ⊗[F] v.adicCompletion F), x ∈ loc v (dualL cm.sig J L) ↔ ∀ z ∈ loc v L, hR cm.sig J (v.adicCompletion F) z x ∈ intV E v) ∧ ∀ x : Fin n → E ⊗[F] Ad F, x ∈ hat F (dualL cm.sig J L) ↔ ∀ z ∈ hat F L, hR cm.sig J (Ad F) z x ∈ OAd F E := by
  intro F E _ _ _ _ _ _ cm n J _ hJ L hL
  have hD := Dual.isLat_dual cm.sig J hJ L hL
  refine ⟨hD, fun v x => ⟨fun hx => Dual.fwd cm.sig J _ _ L x hx, fun h => ?_⟩,
    fun x => ⟨fun hx => Dual.fwd cm.sig J _ _ L x hx, fun h => ?_⟩⟩
  · exact Dual.bwd_loc cm.sig J hJ L hL v x fun a ha => h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · rw [GlobalTheory.T.mem_adelicSpanOfLattice_iff_forall_place F E n _ hD]
    intro v
    refine Dual.bwd_loc cm.sig J hJ L hL v _ fun a ha => ?_
    rw [← Dual.prV_hR]
    exact Dual.prV_int v _ (h _ (Submodule.subset_span ⟨a, ha, rfl⟩))
end GlobalTheory.St.G
