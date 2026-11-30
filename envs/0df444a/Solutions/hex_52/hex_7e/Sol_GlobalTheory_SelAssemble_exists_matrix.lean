-- Prove2me | solution 1 for GlobalTheory.SelAssemble.exists_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:20:11.379512+00:00
-- url     : https://prove2.me/submissions/fe0d5551-8755-4bd6-b037-39156e7f934a

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_33.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfFinite
import Definitions.hex_b6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerTheoremOfLocalComponents
import Theorems.hex_da.hex_e8.Thm_GlobalTheory_SelAssemble_selF_left
import Theorems.hex_ab.hex_93.Thm_GlobalTheory_SelAssemble_selF_colim
import Theorems.hex_3c.hex_09.Thm_GlobalTheory_SelAssemble_selF_obs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelAssemble
open CategoryTheory
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw} {s : X.Sig i} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ] {κ : GE N →* Λˣ}
  {Q : Finset (PlE D.host)} (hM : SelMaps bkP i s κ Q)
include hM
namespace GlobalTheory.SelAssemble
theorem _root_.solution (hK : KernelRep) [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    [Finite (IsLocalRing.ResidueField Λ)] (h1 : SelLeft bkP i s κ Q) (h2 : SelColim bkP i s κ Q)
    (h3 : SelObs bkP i s κ Q) :
    ∃ (a : ℕ) (Φ : Matrix (Fin a) (Fin a) Λ), (∀ b c, ¬ IsUnit (Φ b c)) ∧
    ∃ e : ∀ (B : Type) [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B], Tors Λ B →
      (↥(LinearMap.ker (matAct (M := B) Φ)) ≃ₗ[Λ] ↥(selOn bkP i (Tgl i s) κ B Q)),
    ∀ (B B' : Type) [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B]
      [AddCommGroup B'] [Module Λ B'] [TopologicalSpace B'] [DiscreteTopology B']
      (hB : Tors Λ B) (hB' : Tors Λ B')
      (f : B →ₗ[Λ] B') (x : ↥(LinearMap.ker (matAct (M := B) Φ))) (x' : ↥(LinearMap.ker (matAct (M := B') Φ)))
      (z : Z1 (repOn (Tgl i s) κ B)) (z' : Z1 (repOn (Tgl i s) κ B')),
      (∀ c, x'.1 c = f (x.1 c)) → (∀ g c, z'.1 g c = f (z.1 g c)) →
      (e B hB x).1 = Submodule.Quotient.mk z → (e B' hB' x').1 = Submodule.Quotient.mk z' := by
  obtain ⟨a, Φ, hΦ, e, he⟩ := hK Λ (selF hM) (selF_left hM h1) (selF_colim hM h2) (selF_obs hM h3)
  refine ⟨a, Φ, hΦ, fun B _ _ _ _ hB => (e (ModuleCat.of Λ B) hB).trans (selDsc hM B), ?_⟩
  intro B B' _ _ _ _ _ _ _ _ hB hB' f x x' z z' hx hz hxz
  have e1 := he (ModuleCat.of Λ B) (ModuleCat.of Λ B') hB hB' (ModuleCat.ofHom f) x x' hx
  have e2 : h1Map (Tgl i s) κ (toDsc Λ B).symm.toLinearMap (e (ModuleCat.of Λ B) hB x).1 =
    Submodule.Quotient.mk z := hxz
  have e3 : (e (ModuleCat.of Λ B') hB' x').1 = h1Map (Tgl i s) κ (dscMap f) (e (ModuleCat.of Λ B) hB x).1 :=
    congrArg Subtype.val e1
  change h1Map (Tgl i s) κ (toDsc Λ B').symm.toLinearMap (e (ModuleCat.of Λ B') hB' x').1 = _
  rw [e3, ← h1Map_mk (Tgl i s) κ f z z' hz, ← e2,
    h1Map_comp (Tgl i s) κ (toDsc Λ B).symm.toLinearMap f (f ∘ₗ (toDsc Λ B).symm.toLinearMap) (fun _ => rfl)]
  exact h1Map_comp (Tgl i s) κ _ _ _ (fun _ => rfl) _
end GlobalTheory.SelAssemble
