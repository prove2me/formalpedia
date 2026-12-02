-- Prove2me | solution 1 for UpperTheory.V.Ws.sxUnivD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T17:25:28.917541+00:00
-- url     : https://prove2.me/submissions/62e83215-5b7d-404c-945a-34529b116152

import Definitions.hex_2e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicContMap
import Definitions.hex_de.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_UnivChar
import Definitions.hex_e0.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_UnivRep
import Definitions.hex_d8.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_CoprodOpt
import Definitions.hex_98.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_NearMap
import Definitions.hex_38.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_SxUnivD
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_bd.hex_a0.Thm_UpperTheory_V_Ws_adicCont_map
import Theorems.hex_aa.hex_0b.Thm_UpperTheory_V_Ws_sxCoprodOpt
import Theorems.hex_2b.hex_67.Thm_UpperTheory_V_Ws_sxUnivChar
import Theorems.hex_d9.hex_42.Thm_UpperTheory_V_Ws_sxUnivRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] {Φ : Fr O Γ} (l : ℕ) [Fact l.Prime] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] {a : O →+* Λ}, Φ.Std l a → ∃ (R : Type) (_ : CommRing R) (_ : Algebra Λ R) (_ : IsCO Λ R) (D : RD Φ R), Φ.RUniv a D := by
  intro O Γ _ _ _ _ _ _ Φ l _ Λ _ _ _ _ _ a hS
  haveI := Φ.fin
  haveI := hS.char
  obtain ⟨A, _, _, _, r, hr⟩ := UpperTheory.V.Ws.sxUnivRep l hS
  have hC : ∀ t : Φ.ι × Fin 4, ∃ (B : Type) (_ : CommRing B) (_ : Algebra Λ B) (_ : IsCO Λ B)
      (ψ : Φ.Gv t.1 →* B), AdicCont (maximalIdeal B) ψ ∧
        (∀ s : Φ.Gv t.1, res Λ B (ψ s) = residue Λ (a ((Φ.χ t.2) s))) ∧
        ∀ (R' : Type) [CommRing R'] [Algebra Λ R'] [IsCO Λ R'] (ψ' : Φ.Gv t.1 →* R'),
          AdicCont (maximalIdeal R') ψ' →
            (∀ s : Φ.Gv t.1, res Λ R' (ψ' s) = residue Λ (a ((Φ.χ t.2) s))) →
              ∃! f : B →ₐ[Λ] R', ∀ s, f (ψ s) = ψ' s := by
    intro t
    haveI : CompactSpace (Φ.Gv t.1) := isCompact_iff_compactSpace.mp (hS.closed t.1).isCompact
    let χ : Φ.Gv t.1 →* ResidueField Λ :=
      ((residue Λ).comp a).toMonoidHom.comp ((Units.coeHom O).comp ((Φ.χ t.2).comp (Φ.Gv t.1).subtype))
    have hlc : IsLocallyConstant χ :=
      (hS.ok.lc t.2).comp_continuous continuous_subtype_val
    obtain ⟨B, i1, i2, i3, ψ, h1, h2, h3⟩ := UpperTheory.V.Ws.sxUnivChar l χ (hS.phiv t.1) hlc
    exact ⟨B, i1, i2, i3, ψ, h1, h2, fun R' _ _ _ ψ' h h' => h3 R' ψ' h h'⟩
  choose B iB1 iB2 iB3 ψ hψ1 hψ2 hψ3 using hC
  obtain ⟨R, _, _, _, ι0, j, hU⟩ := @UpperTheory.V.Ws.sxCoprodOpt Λ _ _ _ _ (Φ.ι × Fin 4) _ A _ _ _ B iB1 iB2 iB3
  have hmax : ∀ t (x : B t), x ∈ maximalIdeal (B t) ↔ j t x ∈ maximalIdeal R := by
    intro t x
    rw [← res_eq_zero_iff Λ, ← res_eq_zero_iff Λ, res_map]
  let D : RD Φ R :=
    { r := (Lift.map ι0 r).hom
      ψ := fun v k => (j (v, k) : B (v, k) →+* R).toMonoidHom.comp (ψ (v, k)) }
  refine ⟨R, inferInstance, inferInstance, inferInstance, D, ?_, ?_⟩
  · refine ⟨(hr R).1 ι0, fun i k => (Lift.map ι0 r).cont i k, fun v k => ?_, fun g k => ?_,
      fun g i k hik _ => ?_, fun v k s => ?_⟩
    · exact UpperTheory.V.Ws.adicCont_map (j (v, k) : B (v, k) →+* R) (J := maximalIdeal R)
        (fun x hx => Ideal.mem_comap.mpr ((hmax _ x).mp hx)) (hψ1 (v, k))
    · have := (Lift.map ι0 r).red g k k
      simp [UpperTheory.V.Ws.Fr.splitRD, UpperTheory.V.GradeZeroInterpolatingElement.mapRep, UpperTheory.V.GradeZeroInterpolatingElement.diagRep] at this
      exact this
    · apply (res_eq_zero_iff Λ R _).mp
      have := (Lift.map ι0 r).red g i k
      simp [UpperTheory.V.Ws.Fr.splitRD, UpperTheory.V.GradeZeroInterpolatingElement.mapRep, UpperTheory.V.GradeZeroInterpolatingElement.diagRep, Matrix.diagonal_apply_ne _ hik] at this
      exact this
    · show res Λ R (j (v, k) (ψ (v, k) s)) = _
      rw [res_map]
      exact hψ2 (v, k) s
  · intro R' _ _ _ D' hD'
    have hred : ∀ g i k, res Λ R' (D'.r g i k) = (Φ.splitRD ((residue Λ).comp a)).r g i k := by
      intro g i k
      by_cases hik : i = k
      · subst hik
        simp [UpperTheory.V.Ws.Fr.splitRD, UpperTheory.V.GradeZeroInterpolatingElement.mapRep, UpperTheory.V.GradeZeroInterpolatingElement.diagRep]
        exact hD'.diag g i
      · simp [UpperTheory.V.Ws.Fr.splitRD, UpperTheory.V.GradeZeroInterpolatingElement.mapRep, UpperTheory.V.GradeZeroInterpolatingElement.diagRep, Matrix.diagonal_apply_ne _ hik]
        exact (res_eq_zero_iff Λ R' _).mpr (hD'.off g i k hik (by simp))
    let r' : Lift Λ (Φ.splitRD ((residue Λ).comp a)).r R' := ⟨D'.r, hD'.cont, hred⟩
    obtain ⟨fa, hfa, hfau⟩ := (hr R').2 r' hD'.rep
    have hft : ∀ t, ∃! f : B t →ₐ[Λ] R', ∀ s, f (ψ t s) = D'.ψ t.1 t.2 s :=
      fun t => hψ3 t R' (D'.ψ t.1 t.2) (hD'.contψ t.1 t.2) (hD'.redψ t.1 t.2)
    choose f hf hfu using hft
    obtain ⟨g, ⟨hg1, hg2⟩, hgu⟩ := hU R' fa f
    refine ⟨g, ?_, ?_⟩
    · apply RD.ext
      · have h1 := congrArg Lift.hom hfa
        rw [← hg1] at h1
        ext x i k
        have h2 := congrArg (fun F => F x i k) h1
        simpa [RD.map, Lift.map, UpperTheory.V.GradeZeroInterpolatingElement.mapRep, D, r'] using h2
      · funext v k
        ext s
        show g (j (v, k) (ψ (v, k) s)) = D'.ψ v k s
        rw [← AlgHom.comp_apply, hg2 (v, k), hf]
    · intro f' hf'
      apply hgu
      refine ⟨?_, fun t => ?_⟩
      · apply hfau
        apply Lift.ext
        ext x i k
        have h2 := congrArg (fun E => E.r x i k) hf'
        simpa [RD.map, Lift.map, UpperTheory.V.GradeZeroInterpolatingElement.mapRep, D, r'] using h2
      · apply hfu t
        intro s
        have h2 := congrArg (fun E => E.ψ t.1 t.2 s) hf'
        simpa [RD.map, D] using h2
end UpperTheory.V.Ws
