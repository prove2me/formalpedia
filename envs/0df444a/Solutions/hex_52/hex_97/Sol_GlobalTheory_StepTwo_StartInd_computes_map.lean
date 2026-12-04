-- Prove2me | solution 1 for GlobalTheory.StepTwo.StartInd.computes_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:03:41.059514+00:00
-- url     : https://prove2.me/submissions/4909d978-e327-4716-a740-d292250507e1

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleChangeScalarsBack
import Theorems.hex_f0.hex_fb.Thm_GlobalTheory_StepTwo_StartInd_h1Ch_bijective
import Theorems.hex_5b.hex_49.Thm_GlobalTheory_StepTwo_StartInd_exists_equiv_of_surjective
import Theorems.hex_fd.hex_44.Thm_GlobalTheory_StepTwo_StartInd_ch_mem_selOn
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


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
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.StepTwo GlobalTheory.StepTwo.StartInd
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X) (i : X.Tw)
namespace GlobalTheory.StepTwo.StartInd
theorem _root_.solution (s : X.Sig i) (M : ℕ) {ι ι' : Type} (d : ι → (GE N →* Multiplicative (ZMod (X.l i ^ M))))
    (d' : ι' → (GE N →* Multiplicative (ZMod (X.l i ^ M)))) (π : abelian₂ X i M ι →ₐ[X.O0 i] abelian₂ X i M ι')
    (hπ : Function.Surjective π) (hκ : ∀ g, π (delInv i M d g : (abelian₂ X i M ι)ˣ) = (delInv i M d' g : (abelian₂ X i M ι')ˣ))
    (Q Q' : Finset (PlE D.host))
    (hQ : ∀ (B : Type) [AddCommGroup B] [Module (abelian₂ X i M ι') B] [TopologicalSpace B] [DiscreteTopology B],
      (∀ b : B, ∃ n : ℕ, (X.l i ^ n) • b = 0) →
      selOn bkP i (Tgl i s) (delInv i M d') B Q' = selOn bkP i (Tgl i s) (delInv i M d') B Q)
    {a : ℕ} (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M ι)) (h : Computes bkP i s M d Q Φ) :
    Computes bkP i s M d' Q' (Φ.map π) := by
  obtain ⟨e, he⟩ := h
  have key := fun (B : Type) [AddCommGroup B] [Module (abelian₂ X i M ι') B] [TopologicalSpace B] [DiscreteTopology B]
      (hB : ∀ b : B, ∃ n : ℕ, (X.l i ^ n) • b = 0) =>
    letI : Module (abelian₂ X i M ι) B := Module.compHom B (π : abelian₂ X i M ι →+* abelian₂ X i M ι')
    exists_equiv_of_surjective (π : abelian₂ X i M ι →+* abelian₂ X i M ι') hπ (V := Fin a → B) (fun _ _ => rfl)
      (LinearMap.ker (matAct (M := B) Φ)) (LinearMap.ker (matAct (M := B) (Φ.map π))) (fun _ => Iff.rfl)
      (selOn bkP i (Tgl i s) (delInv i M d) B Q) (selOn bkP i (Tgl i s) (delInv i M d') B Q')
      (ch i π hκ (Tgl i s) (B := B) fun _ _ => rfl) (h1Ch_bijective _ _ _ _ _)
      (fun x => by rw [hQ B hB]; exact ch_mem_selOn bkP i π hκ _ _ hπ Q x) (e B hB)
  choose e' he' using key
  refine ⟨e', fun B B' _ _ _ _ _ _ _ _ hB hB' f x x' z z' hx hz h0 => ?_⟩
  letI : Module (abelian₂ X i M ι) B := Module.compHom B (π : abelian₂ X i M ι →+* abelian₂ X i M ι')
  letI : Module (abelian₂ X i M ι) B' := Module.compHom B' (π : abelian₂ X i M ι →+* abelian₂ X i M ι')
  let f₀ : B →ₗ[abelian₂ X i M ι] B' := ⟨f.toAddHom, fun c b => f.map_smul (π c) b⟩
  rw [he'] at h0 ⊢
  have h1 := he B B' hB hB' f₀ ⟨x.1, x.2⟩ ⟨x'.1, x'.2⟩
    (continuousCocycleChangeScalarsBack _ _ (repOn_eq i π hκ (Tgl i s) (B := B) fun _ _ => rfl) z)
    (continuousCocycleChangeScalarsBack _ _ (repOn_eq i π hκ (Tgl i s) (B := B') fun _ _ => rfl) z') hx hz ((h1Ch_bijective _ _ _ _ _).1 h0)
  exact congrArg (ch i π hκ (Tgl i s) (B := B') fun _ _ => rfl) h1
end GlobalTheory.StepTwo.StartInd
