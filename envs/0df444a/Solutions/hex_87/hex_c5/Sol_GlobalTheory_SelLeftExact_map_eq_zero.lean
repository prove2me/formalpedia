-- Prove2me | solution 1 for GlobalTheory.SelLeftExact.map_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:04:31.412478+00:00
-- url     : https://prove2.me/submissions/f584bd67-db49-41ae-98a9-e8f385d6708f

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_Gal_mem_riemannRochSpace_iff_regularAt_everywhere


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelLeftExact
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X) (i : X.Tw) (s : X.Sig i) {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ]
  (κ : GE N →* Λˣ) (Q : Finset (PlE D.host))
namespace GlobalTheory.SelLeftExact
theorem _root_.solution (h : NoInv i s κ) {B C : Type} [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    (hC : Tors Λ C) (q : B →ₗ[Λ] C) (m : Fin D.R.r → B)
    (hm : ∀ g a, q ((repOn (Tgl i s) κ B g m - m) a) = 0) (a : Fin D.R.r) : q (m a) = 0 := by
  letI : TopologicalSpace C := ⊥
  haveI : DiscreteTopology C := ⟨rfl⟩
  have h1 : q.compLeft (Fin D.R.r) m ∈ H0 (repOn (Tgl i s) κ C) := by
    rw [mem_riemannRochSpace_iff_regularAt_everywhere]
    intro g
    rw [← repOn_map, ← sub_eq_zero, ← map_sub]
    exact funext (hm g)
  rw [h C hC, Submodule.mem_bot] at h1
  exact congrFun h1 a
end GlobalTheory.SelLeftExact
