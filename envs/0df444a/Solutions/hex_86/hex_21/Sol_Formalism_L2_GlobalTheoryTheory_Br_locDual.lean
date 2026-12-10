-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.locDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T11:18:20.977861+00:00
-- url     : https://prove2.me/submissions/8e09c887-1623-489d-8992-e53dc2449936

import Definitions.hex_47.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SelfDualPHolds
import Definitions.hex_a8.hex_34.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapPropertiesOfSymmetricForms
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Theorems.hex_a1.hex_c1.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Br_bc_val__e11ae8218052
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_26.hex_5d.Thm_Formalism_L2_G_Cmp_prV_incl
import Theorems.hex_b4.hex_e2.Thm_Formalism_L2_GlobalTheoryTheory_Br_latS_prV
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (w : HeightOneSpectrum (𝓞 F)) (g : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Λ : Submodule (𝓞 E) (Fin n → E))
    (z : Fin n → E) (hz : z ∈ Formalism.UG.CS.globLat g Λ) :
    ((bc (prV (E := E) w) g)⁻¹ : GL (Fin n) (E ⊗[F] w.adicCompletion F)).1 *ᵥ (fun a => inclE (F := F) (w.adicCompletion F) (z a)) ∈
      latS (F := F) (w.adicCompletion F) (intV E w) Λ := by
  have h1 : ((g⁻¹ : GL (Fin n) _) : Matrix _ _ _) *ᵥ (fun a => inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (z a)) ∈
      latS (F := F) (FiniteAdeleRing (𝓞 F) F) (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) Λ := hz
  have h2 := latS_prV w _ _ h1
  have e : ((bc (prV (E := E) w) g)⁻¹ : GL (Fin n) (E ⊗[F] w.adicCompletion F)).1 *ᵥ
      (fun a => inclE (F := F) (w.adicCompletion F) (z a)) =
      fun j => prV (E := E) w ((((g⁻¹ : GL (Fin n) _) : Matrix _ _ _) *ᵥ
        (fun a => inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (z a))) j) := by
    rw [← map_inv, bc_val']
    funext j
    rw [RingHom.map_mulVec]
    have hc : (⇑(prV (E := E) w) ∘ fun a => inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (z a)) =
        fun a => inclE (F := F) (w.adicCompletion F) (z a) := by
      funext a
      exact RingHom.congr_fun (Formalism.L2.G.Cmp.prV_incl (E := E) w) (z a)
    rw [hc]
  rw [e]
  exact h2
end Formalism.L2.GlobalTheoryTheory.Br
