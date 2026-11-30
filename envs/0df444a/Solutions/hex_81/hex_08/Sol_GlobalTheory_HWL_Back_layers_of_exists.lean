-- Prove2me | solution 1 for GlobalTheory.HWL.Back.layers_of_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:12:56.666834+00:00
-- url     : https://prove2.me/submissions/2d289c57-1887-4c15-8556-84b92371bcc3

import Mathlib
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_10.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LayersOfExists
import Theorems.hex_97.hex_87.Thm_GlobalTheory_HWL_Back_exists_layers
import Theorems.hex_76.hex_dc.Thm_GlobalTheory_HWL_Back_zeta_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Back
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open scoped Classical
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 2000000
namespace GlobalTheory.HWL.Back
theorem _root_.solution (P : LocPrime l) (AI : LocAinf l P) (H : LocHW l P) (F : LocFon l P AI H)
    (C : LocCmpT l P AI H F) (K : FinExt l) (s : ℕ) (LL : FinExt l) (g : Good K s LL) :
    Nonempty (Layers P AI K s LL) := by
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  haveI : Nontrivial P.R.BdR := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    apply (P.PD K).not_mem_filtration_two
    rw [Subsingleton.elim ((P.PD K).ι (P.PD K).t) 0]
    exact Submodule.zero_mem _
  obtain ⟨Γ, R, I, E', Mo, h1, h2, ⟨Cl⟩, ⟨Cm⟩⟩ :=
    exists_layers (O := ↥(OL LL)) Subtype.val_injective (C.C K s LL g).tie (H.W_proj K s LL g)
      (fun ι ζ h => by
        have h1 : ζ ^ (l ^ s) = 1 := by
          apply ι.toRingHom.injective
          change ι (ζ ^ (l ^ s)) = ι 1
          rw [map_pow, h, ← map_pow, zeta_pow, map_one, map_one]
        obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : l.Prime)).mp (orderOf_dvd_of_pow_eq_one h1)
        refine ⟨k, ?_⟩
        rw [P.PD_p, ← hk]
        exact IsPrimitiveRoot.orderOf _)
      (H.W_s K s LL g)
  refine ⟨⟨Γ, R, I, ?_, E', Mo, Cl, Cm⟩⟩
  intro c m hm hl hc xb hx o ho
  rw [h2]
  exact (F.E K s LL g).inertia_action_on_roots c m hm hl hc xb hx o (fun i => by rw [ho, h1])
end GlobalTheory.HWL.Back
