-- Prove2me | solution 1 for GlobalTheory.ResRecip.local_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:12.930816+00:00
-- url     : https://prove2.me/submissions/c6b39930-3399-4b14-b98d-7a006db84514

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_16.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TamePairingStatement
import Definitions.hex_84.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvCupPairingOfInvCupCharactersStatement
import Definitions.hex_f1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumInvEqZeroOfUnramifiedCocycleStatement
import Definitions.hex_94.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleUnramifiedOutsideVanishOnKernelStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActsTriviallyResidualOfComplexConjugateStatement
import Definitions.hex_da.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCupPairingReducedCocyclesStatement
import Definitions.hex_11.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityAuxiliaryPlacesSecondHalf
import Theorems.hex_d4.hex_3f.Thm_GlobalTheory_ResRecip_conj_root
import Theorems.hex_9a.hex_c6.Thm_GlobalTheory_ResRecip_red_T_of_resTriv
import Theorems.hex_f7.hex_06.Thm_GlobalTheory_ResRecip_red_dual_of_resTriv
import Theorems.hex_56.hex_35.Thm_GlobalTheory_ResRecip_cycMod_of_resTriv
import Theorems.hex_e9.hex_47.Thm_GlobalTheory_ResRecip_continuous_cConj
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_41.hex_be.Thm_Formalism_FrobeniusOrbits_Discr_conj_root
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_6f.Thm_Formalism_FrobeniusOrbits_RealCyclotomicSubfield_conj_root
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e6.hex_b5.Thm_GlobalTheory_AntiRamConj_mem_moveVal
import Theorems.hex_7e.hex_d7.Thm_GlobalTheory_T_actsTriviallyResidual_of_complexConjugate
import Theorems.hex_24.hex_cc.Thm_GlobalTheory_T_inv_cup_pairing_of_inv_cup_characters_alt
import Theorems.hex_2a.hex_47.Thm_GlobalTheory_T_tame_pairing_statement
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_TwistDet_cConj_apply
import Theorems.hex_c0.hex_75.Thm_GlobalTheory_TwistDet_cConj_mem_ine
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
import Theorems.hex_f2.hex_95.Thm_ReciprocityTheory_Gal_isClosed_Dec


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
  GlobalTheory.Published.PoitouTate GlobalTheory.ResSel GlobalTheory.PrimeToInertia GlobalTheory.TwistDet GlobalTheory.AntiRamConj
open GlobalTheory GlobalTheory.ResRecip
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {i : X.Tw} {s : X.Sig i}
  {K : Type} [Field K] [Algebra (X.O0 i) K] [TopologicalSpace K] [DiscreteTopology K]
  {ρ : GE N →* GL (Fin D.R.r) (X.O0 i)}
namespace GlobalTheory.ResRecip
theorem _root_.solution (hT : TameLocal) {bkP : BKPh X} (h : GalHyp bkP i s) (hK : IsRes i K) (hρ : IsDual i s ρ)
    {ζ : N.Om} (hζ : IsPrimitiveRoot ζ (X.l i ^ 1)) {inv : InvFam D.host.E N.Om (X.l i) 1}
    (hinv : IsLocalInvariants ζ inv) {P : PlE D.host} (hl : P ∉ placesOver D.host.E (X.l i))
    (hq : normV P ≡ 1 [MOD X.l i ^ 1]) (hP : ∀ g ∈ DecV N P, ResTriv i s g) {M : ℕ} (hM : 1 ≤ M)
    (d : GE N →* Multiplicative (ZMod (X.l i ^ M))) (hd : IsOpen (d.ker : Set (GE N))) {γ φ : GE N}
    (hγ : γ ∈ Ine (F := D.host.E) (N.plOm.1 P)) (hdγ : d γ = Multiplicative.ofAdd 1)
    (hφ : IsFrob (N.plOm.1 P) (normV P) φ) :
    ∃ u : (ZMod (X.l i ^ 1))ˣ, ∀ (lam : K →+ ZMod (X.l i ^ 1)) (x : Z1 (red i K (Tgl i s))) (y : Z1 (red i K ρ)),
      (∀ σ ∈ Ine (F := D.host.E) (N.plOm.1 P), y.1 σ = 0) →
      (∀ σ ∈ Ine (F := D.host.E) (moveVal X.cc (N.plOm.1 P)), y.1 σ = 0) →
      inv _ (Submodule.Quotient.mk (locZ (N.plOm.1 P) (cupZ hK hρ lam x y))) = (u : ZMod (X.l i ^ 1)) * lam (x.1 γ ⬝ᵥ y.1 φ) ∧
      inv _ (Submodule.Quotient.mk (locZ (moveVal X.cc (N.plOm.1 P)) (cupZ hK hρ lam x y))) =
        -((u : ZMod (X.l i ^ 1)) * lam (x.1 (cConj X γ) ⬝ᵥ y.1 (cConj X φ))) := by
  have hA := N.plOm.2 P
  haveI : IsGalois D.host.E N.Om := {}
  haveI : CompactSpace (DecV N P) := isCompact_iff_compactSpace.1 (isClosed_Dec _).isCompact
  have hcyc : ∀ g : DecV N P, cycMod D.host.E N.Om (X.l i) 1 g = 1 := fun g => cycMod_of_resTriv hK (hP g g.2)
  have hP' : ∀ g : DecV N P, ResTriv i s (cConj X g) := fun g =>
    GlobalTheory.T.actsTriviallyResidual_of_complexConjugate D N X i s h.2.2.1 g _ (cConj_apply X g) (hP g g.2)
  obtain ⟨u, hu⟩ := GlobalTheory.T.tame_pairing_statement hT D.host.E N.Om (X.l i) _ P hA hl hq hcyc (inv _) (hinv.1 _ _ hA).1 M hM d hd
    ⟨γ, Ine_le_Dec _ hγ⟩ ⟨φ, hφ.1⟩ hγ hdγ hφ
  refine ⟨u, fun lam x y hy hy' => ?_⟩
  have hμ : ∀ (g : DecV N P) m, muLoc D.host.E (X.l i) 1 (N.plOm.1 P) g m = m := fun g m => by
    change ((cycMod D.host.E N.Om (X.l i) 1 g : (ZMod (X.l i ^ 1))ˣ) : ZMod (X.l i ^ 1)) * m = m
    rw [hcyc, Units.val_one, one_mul]
  have key := GlobalTheory.T.inv_cup_pairing_of_inv_cup_characters_alt (DecV N P) (X.l i) _ hμ (inv _) _ u _ _ hu (Fin D.R.r → K) (Fin D.R.r → K)
    (fun m => by rw [← Nat.cast_smul_eq_nsmul K, l_eq_zero hK, zero_smul])
    ((LinearMap.toAddMonoidHom'.comp (dotProductBilin K K).toAddMonoidHom).compr₂ lam)
  constructor
  · exact key (fun g => x.1 g) (fun g => y.1 g) (x.2.1.comp continuous_subtype_val) (y.2.1.comp continuous_subtype_val)
      (fun g h => by rw [Subgroup.coe_mul, x.2.2, red_T_of_resTriv hK (hP g g.2)])
      (fun g h => by rw [Subgroup.coe_mul, y.2.2, red_dual_of_resTriv hK hρ (hP g g.2)])
      (fun g hg => hy g hg) _ (fun g h => by
        change lam (x.1 g ⬝ᵥ red i K ρ g (y.1 h)) = lam (x.1 g ⬝ᵥ y.1 h)
        rw [red_dual_of_resTriv hK hρ (hP g g.2)])
  · have hc : Continuous ((cConj X).comp (DecV N P).subtype) := continuous_cConj.comp continuous_subtype_val
    let w : Z2 (muLoc D.host.E (X.l i) 1 (N.plOm.1 P)) :=
      compatiblePairCocycles2 (muRep D.host.E N.Om (X.l i) 1) _ ((cConj X).comp (DecV N P).subtype) hc LinearMap.id continuous_id
        (fun g m => by
          rw [hμ]
          change ((cycMod D.host.E N.Om (X.l i) 1 (cConj X g) : (ZMod (X.l i ^ 1))ˣ) : ZMod (X.l i ^ 1)) * m = m
          rw [cycMod_of_resTriv hK (hP' g), Units.val_one, one_mul]) (cupZ hK hρ lam x y)
    have h1 := key (fun g => x.1 (cConj X g)) (fun g => y.1 (cConj X g)) (x.2.1.comp hc) (y.2.1.comp hc)
      (fun g h => by rw [Subgroup.coe_mul, map_mul, x.2.2, red_T_of_resTriv hK (hP' g)])
      (fun g h => by rw [Subgroup.coe_mul, map_mul, y.2.2, red_dual_of_resTriv hK hρ (hP' g)])
      (fun g hg => hy' _ (cConj_mem_ine X hg)) w (fun g h => by
        change lam (x.1 (cConj X g) ⬝ᵥ red i K ρ (cConj X g) (y.1 (cConj X h))) =
          lam (x.1 (cConj X g) ⬝ᵥ y.1 (cConj X h))
        rw [red_dual_of_resTriv hK hρ (hP' g)])
    have h2 := hinv.2 X.cc D.host.conj.toRingEquiv (cc_algebraMap X) (-1) (conj_root X.cc_cm hζ) _
      (moveVal X.cc (N.plOm.1 P)) P hA (fun x => by rw [mem_moveVal, RingEquiv.symm_apply_apply]) (-w)
      (locZ _ (cupZ hK hρ lam x y)) (fun g h g' h' hg hh => by
        have e : ∀ {a b : GE N}, (∀ x, b (X.cc x) = X.cc (a x)) → b = cConj X a := fun hab => by
          ext x
          rw [cConj_apply, ← hab, RingEquiv.apply_symm_apply]
        change (cupZ hK hρ lam x y).1 (g', h') = -1 * -(cupZ hK hρ lam x y).1 (cConj X g, cConj X h)
        rw [e hg, e hh, neg_one_mul, neg_neg])
    rw [h2, Submodule.Quotient.mk_neg, map_neg, h1]
    rfl
end GlobalTheory.ResRecip
