-- Prove2me | solution 1 for UpperTheory.V.X.So.locKill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:40.331219+00:00
-- url     : https://prove2.me/submissions/03c275d4-1b64-41d7-bda5-7aa7b95ba0db

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_69.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoContLev
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_7d.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocCard
import Definitions.hex_91.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoScal
import Definitions.hex_59.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDualEmb
import Definitions.hex_18.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDecNe
import Definitions.hex_4b.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_QoFacts
import Definitions.hex_05.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocKill
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_14.hex_a3.Thm_UpperTheory_V_IsConjOm_cyc
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_10.hex_72.Thm_UpperTheory_V_X_So_contLev
import Theorems.hex_bb.hex_3f.Thm_UpperTheory_V_X_So_decNe
import Theorems.hex_a7.hex_c4.Thm_UpperTheory_V_X_So_dualEmb
import Theorems.hex_cb.hex_21.Thm_UpperTheory_V_X_So_levFacts
import Theorems.hex_2b.hex_22.Thm_UpperTheory_V_X_So_locCard
import Theorems.hex_51.hex_4a.Thm_UpperTheory_V_X_So_scal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X
namespace UpperTheory.V.X.So
theorem _root_.solution :
    LocalFiniteness → LocalTateDuality → LocalEulerChar → ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (ψ : G k Ω →* Oˣ), IsOpen (ψ.ker : Set (G k Ω)) → ∀ n : ℤ, n ≠ 0 → n ≠ 1 → ∀ (v : HeightOneSpectrum (𝓞 k)) (A : ValuationSubring Ω), IsPlaceOver A v → ((l : ℕ) : 𝓞 k) ∉ v.asIdeal → ∃ B : ℕ, ∀ (a : O) (M : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation O (Dec (F := k) A) M), IsLev a ((ψ * chiO k Ω l O ^ n).comp (Dec (F := k) A).subtype) ρ → Finite (H1 ρ) ∧ Nat.card (H1 ρ) ≤ B := by
  intro hFin hTate hEul k Ω _ _ _ _ _ l _ O _ _ _ _ _ ψ hψ n hn0 hn1 v A hA hl
  obtain ⟨g₁, hg₁D, hg₁⟩ := So.decNe k Ω l O ψ hψ n hn0 v A hA
  have hψ' : IsOpen ((ψ⁻¹).ker : Set (G k Ω)) := by
    have hk : (ψ⁻¹).ker = ψ.ker := by
      ext g
      simp [MonoidHom.mem_ker]
    rw [hk]
    exact hψ
  obtain ⟨g₂, hg₂D, hg₂⟩ :=
    So.decNe k Ω l O ψ⁻¹ hψ' (1 - n) (sub_ne_zero.mpr (Ne.symm hn1)) v A hA
  set d₁ : O := (((ψ * chiO k Ω l O ^ n) g₁ : Oˣ) : O) - 1 with hd₁
  set d₂ : O := (((ψ⁻¹ * chiO k Ω l O ^ (1 - n)) g₂ : Oˣ) : O) - 1 with hd₂
  have hd₁0 : d₁ ≠ 0 := by
    intro h
    apply hg₁
    apply Units.ext
    simpa [hd₁, sub_eq_zero] using h
  have hd₂0 : d₂ ≠ 0 := by
    intro h
    apply hg₂
    apply Units.ext
    simpa [hd₂, sub_eq_zero] using h
  obtain ⟨hM0fin, ⟨r₀, -, hr₀k⟩, -⟩ :=
    So.levFacts l O d₂ hd₂0 (O ⧸ Ideal.span {d₂}) ⟨LinearEquiv.refl O _⟩
  haveI := hM0fin
  haveI : NeZero (l ^ r₀) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  haveI : Module (ZMod (l ^ r₀)) (O ⧸ Ideal.span {d₂}) := AddCommGroup.zmodModule hr₀k
  obtain ⟨ι₀, -, hι₀rng, -⟩ :=
    So.dualEmb l O d₂ hd₂0 r₀ (O ⧸ Ideal.span {d₂}) ⟨LinearEquiv.refl O _⟩
  haveI hTfin : Finite (TDual (ZMod (l ^ r₀)) (O ⧸ Ideal.span {d₂})) := by
    unfold TDual Module.Dual
    exact Finite.of_injective
      (fun f : (O ⧸ Ideal.span {d₂}) →ₗ[ZMod (l ^ r₀)] ZMod (l ^ r₀) => (f : (O ⧸ Ideal.span {d₂}) → ZMod (l ^ r₀)))
      (fun f g h => LinearMap.ext (congrFun h))
  refine ⟨Nat.card (O ⧸ Ideal.span {d₁}) *
    Nat.card (TDual (ZMod (l ^ r₀)) (O ⧸ Ideal.span {d₂})), ?_⟩
  intro a M _ _ _ _ ρ hρ
  obtain ⟨hMfin, ⟨r, hr, hrk⟩, hMt⟩ := So.levFacts l O a hρ.ne M hρ.cyc
  haveI := hMfin
  haveI : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  haveI : Module (ZMod (l ^ r)) M := AddCommGroup.zmodModule hrk
  set ρZ := lkRepZ (l ^ r) ρ with hρZ
  have hρZapp : ∀ g m, ρZ g m = ρ g m := fun g m => rfl
  let ρG : Representation O (G k Ω) M :=
    (Module.toModuleEnd O (S := O) M).toMonoidHom.comp
      ((Units.coeHom O).comp (ψ * chiO k Ω l O ^ n))
  have hρG : IsLev a (ψ * chiO k Ω l O ^ n) ρG := ⟨hρ.ne, hρ.cyc, fun g m => rfl⟩
  have hcG := So.contLev k Ω l O ψ n hψ a M ρG hρG
  have hcZ : ReciprocityTheory.Gal.ContAction ρZ := by
    have hf : (fun p : Dec (F := k) A × M => ρZ p.1 p.2) =
        (fun p : G k Ω × M => ρG p.1 p.2) ∘ (fun p : Dec (F := k) A × M => ((p.1 : G k Ω), p.2)) := by
      funext p
      rw [hρZapp, hρ.act]
      rfl
    unfold ReciprocityTheory.Gal.ContAction
    rw [hf]
    exact hcG.comp (continuous_subtype_val.prodMap continuous_id)
  let τ : Representation (ZMod (l ^ r)) (Dec (F := k) A) (TDual (ZMod (l ^ r)) M) :=
    { toFun := fun g => ((cycMod k Ω l r (g : G k Ω) : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) • (ρZ g⁻¹).dualMap
      map_one' := by
        refine LinearMap.ext fun φ => LinearMap.ext fun m => ?_
        show ((cycMod k Ω l r ((1 : Dec (F := k) A) : G k Ω) : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) *
          φ (ρZ 1⁻¹ m) = φ m
        simp
      map_mul' := by
        intro g h
        refine LinearMap.ext fun φ => LinearMap.ext fun m => ?_
        show ((cycMod k Ω l r ((g * h : Dec (F := k) A) : G k Ω) : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) *
            φ (ρZ (g * h)⁻¹ m) =
          ((cycMod k Ω l r (g : G k Ω) : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) *
            (((cycMod k Ω l r (h : G k Ω) : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) * φ (ρZ h⁻¹ (ρZ g⁻¹ m)))
        rw [mul_inv_rev, map_mul, Module.End.mul_apply, Subgroup.coe_mul, map_mul, Units.val_mul, mul_assoc] }
  have hτ : ∀ (g : Dec (F := k) A) (φ : TDual (ZMod (l ^ r)) M) (m : M),
      τ g φ m = ((cycMod k Ω l r (g : G k Ω) : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) * φ (ρZ g⁻¹ m) :=
    fun g φ m => rfl
  have hEq := (hEul k Ω l r M A ρZ v hr hA hcZ).2 hl
  obtain ⟨hH1f, -, hH2⟩ := So.locCard hFin hTate k Ω l r hr v A hA M ρZ hcZ τ hτ
  have hB1 : Nat.card (H0 ρZ) ≤ Nat.card (O ⧸ Ideal.span {d₁}) := by
    have hmem : ∀ x : H0 ρZ, d₁ • (x : M) = 0 := by
      intro x
      have hx := (Representation.mem_invariants ρZ (x : M)).mp x.2 ⟨g₁, hg₁D⟩
      rw [hρZapp, hρ.act] at hx
      rw [hd₁, sub_smul, one_smul, sub_eq_zero]
      exact hx
    refine le_trans ?_ (hMt d₁ hd₁0)
    refine Nat.card_le_card_of_injective (fun x => ⟨(x : M), hmem x⟩) ?_
    intro x y h
    exact Subtype.ext (congrArg (fun z : {m : M // d₁ • m = 0} => (z : M)) h)
  have hB2 : Nat.card (H0 τ) ≤ Nat.card (TDual (ZMod (l ^ r₀)) (O ⧸ Ideal.span {d₂})) := by
    obtain ⟨ι, hιinj, -, hιact⟩ := So.dualEmb l O a hρ.ne r M hρ.cyc
    have hu : (algebraMap ℤ_[l] O) ((cycZ k Ω l g₂ : ℤ_[l]ˣ) : ℤ_[l]) *
        (((ψ * chiO k Ω l O ^ n) g₂⁻¹ : Oˣ) : O) =
        (((ψ⁻¹ * chiO k Ω l O ^ (1 - n)) g₂ : Oˣ) : O) := by
      have hc : (algebraMap ℤ_[l] O) ((cycZ k Ω l g₂ : ℤ_[l]ˣ) : ℤ_[l]) =
          ((chiO k Ω l O g₂ : Oˣ) : O) := rfl
      rw [hc, ← Units.val_mul]
      congr 1
      simp only [map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.zpow_apply, zpow_sub,
        zpow_one, mul_inv, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    have hmem : ∀ φ : H0 τ, ι (φ : TDual (ZMod (l ^ r)) M) ∈ Set.range ι₀ := by
      intro φ
      rw [← hι₀rng]
      have hinv := (Representation.mem_invariants τ (φ : TDual (ZMod (l ^ r)) M)).mp φ.2 ⟨g₂, hg₂D⟩
      have key := hιact ((cycZ k Ω l g₂ : ℤ_[l]ˣ) : ℤ_[l]) (((ψ * chiO k Ω l O ^ n) g₂⁻¹ : Oˣ) : O)
        (φ : TDual (ZMod (l ^ r)) M) (τ ⟨g₂, hg₂D⟩ φ) (fun m => by
          rw [hτ, hρZapp, hρ.act]
          rfl)
      rw [hinv, hu] at key
      rw [hd₂, sub_smul, one_smul, ← key, sub_self]
    refine Nat.card_le_card_of_injective (fun φ => Classical.choose (hmem φ)) ?_
    intro φ₁ φ₂ h
    have h1 := Classical.choose_spec (hmem φ₁)
    have h2 := Classical.choose_spec (hmem φ₂)
    apply Subtype.ext
    apply hιinj
    rw [← h1, ← h2]
    exact congrArg ι₀ h
  obtain ⟨-, ⟨e1⟩, -⟩ := So.scal O (ZMod (l ^ r)) (Dec (F := k) A) M ρ ρZ (fun g m => rfl)
  haveI := hH1f
  refine ⟨Finite.of_equiv _ e1.symm.toEquiv, ?_⟩
  rw [Nat.card_congr e1.toEquiv, hEq, hH2]
  exact Nat.mul_le_mul hB1 hB2
end UpperTheory.V.X.So
