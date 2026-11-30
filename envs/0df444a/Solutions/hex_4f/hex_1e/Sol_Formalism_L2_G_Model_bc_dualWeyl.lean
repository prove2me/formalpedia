-- Prove2me | solution 1 for Formalism.L2.G.Model.bc_dualWeyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:48.977525+00:00
-- url     : https://prove2.me/submissions/1eef67fa-c443-4c6a-80dc-7b45909eff21

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Theorems.hex_f5.hex_c3.Thm_Formalism_GradedWeylDivisibility_bidetMem
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_cc.hex_b4.Thm_Formalism_GradedWeylDivisibility_ldlat_map_bidet
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] [IsDomain R'] (φ : R →+* R') (k n : ℕ)
    (ν : Fin n → ℕ) : BC (MvPolynomial.map φ) (dualWeyl R k n ν) (dualWeyl R' k n ν) := by
  unfold BC
  apply le_antisymm
  · obtain ⟨b', hb', h2⟩ := sSBasis R' k n ν
    rw [← hb'.2.1, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨-, -, K, sz, hsz, I, hshape, -, hbm⟩ := h2 i
    rw [hbm]
    apply Submodule.subset_span
    refine ⟨bideterminant R sz hsz I, ?_, ldlat_map_bidet φ sz hsz I⟩
    have := bidetMem R k n K sz hsz I
    rw [hshape] at this
    exact this
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact dualWeylMap R R' φ k n ν f hf
end Formalism.L2.G.Model
