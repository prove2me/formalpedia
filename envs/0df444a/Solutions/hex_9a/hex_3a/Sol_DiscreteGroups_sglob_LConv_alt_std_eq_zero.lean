-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.alt_std_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:26:02.66375+00:00
-- url     : https://prove2.me/submissions/53429ebf-57fb-4885-afa4-3fce365ed42a

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_a7.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvAltA
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] {M : ℕ}
    (hM : Module.finrank ℂ A < M) (b : Fin M → A) :
    ∑ σ : Equiv.Perm (Fin M), ((Equiv.Perm.sign σ : ℤ) : ℂ) • (List.ofFn fun i => b (σ i)).prod = 0 := by
  have hdep : ¬ LinearIndependent ℂ b := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  have h := (MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin ℂ M A)).map_linearDependent b hdep
  rw [MultilinearMap.alternatization_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply, Units.smul_def,
    Int.cast_smul_eq_zsmul]
end DiscreteGroups.sglob.LConv
