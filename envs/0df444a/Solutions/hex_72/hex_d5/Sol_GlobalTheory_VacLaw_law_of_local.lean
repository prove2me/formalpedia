-- Prove2me | solution 1 for GlobalTheory.VacLaw.law_of_local
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:02:50.980603+00:00
-- url     : https://prove2.me/submissions/c43796f8-e76b-4acf-b051-491649d960ac

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_5d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliserStatement
import Definitions.hex_55.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmulStatement
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_1c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionVacuumEqResidueDetCharOfFrameStabilize
import Theorems.hex_19.hex_77.Thm_GlobalTheory_IdemRes_resS_idem_eq_one
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_T_exists_local_products_tendsto_frameStabiliser
import Theorems.hex_51.hex_5d.Thm_GlobalTheory_VacLaw_detScal_mul
import Theorems.hex_4d.hex_14.Thm_GlobalTheory_VacLaw_detScal_one
import Theorems.hex_dd.hex_72.Thm_GlobalTheory_VacLaw_redFn_congr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacLaw
variable {D : D7}
theorem solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (e : AE D) (P : Finset (Pl D.host.E))
    (c : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) {W : Type} (ρ : GA D V →* Module.End ℂ (W → ℂ)) (f : W → ℂ)
    (he : IsIdemSum e P) (hc : ∀ w, Continuous fun k => ρ k f w)
    (hloc : ∀ k ∈ GfC V, finE V k ∈ St β → ∀ v ε, IsPlaceIdem D v ε → SuppPl ε V k →
      ρ k f = ((detScal V β P c k : ℂˣ) : ℂ) • f) :
    ∀ g ∈ GfC V, finE V g ∈ St β → ρ g f = ((detScal V β P c g : ℂˣ) : ℂ) • f := by
  intro g hg hgS
  obtain ⟨γ, hγ, hs⟩ := GlobalTheory.T.exists_local_products_tendsto_frameStabiliser D V β g hg hgS
  obtain ⟨⟨es, hes, rfl⟩, _⟩ := he

  have hfin : ∀ (k : GA D V) (i j : Fin V.rank),
      ((finE V k : GL (Fin V.rank) (Lev.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) i j =
        toEAf D (Formalism.L2.Theta.mt V k i j) := by
    intro k i j
    simp [finE, Formalism.UG.bc, finHom, Formalism.L2.Theta.mt, toEAf, swapAE, Formalism.L2.Theta.finPart]

  have hgen : ∀ k ∈ Subgroup.closure
      {k : GA D V | k ∈ GfC V ∧ finE V k ∈ St β ∧ ∃ v ε, IsPlaceIdem D v ε ∧ SuppPl ε V k},
      k ∈ GfC V ∧ finE V k ∈ St β ∧ ρ k f = ((detScal V β P c k : ℂˣ) : ℂ) • f := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem k hk =>
      obtain ⟨hk1, hk2, v, ε, hv, hsupp⟩ := hk
      exact ⟨hk1, hk2, hloc k hk1 hk2 v ε hv hsupp⟩
    | one =>
      refine ⟨(GfC V).one_mem, ?_, ?_⟩
      · rw [map_one]
        exact (St β).one_mem
      · simp [detScal_one]
    | mul k l _ _ hk hl =>
      obtain ⟨hk1, hk2, hk3⟩ := hk
      obtain ⟨hl1, hl2, hl3⟩ := hl
      refine ⟨(GfC V).mul_mem hk1 hl1, ?_, ?_⟩
      · rw [map_mul]
        exact (St β).mul_mem hk2 hl2
      · rw [detScal_mul V β P c hk2 hl2, ρ.map_mul, Module.End.mul_apply, hl3, LinearMap.map_smul, hk3, smul_smul,
          Units.val_mul, mul_comm]
    | inv k _ hk =>
      obtain ⟨hk1, hk2, hk3⟩ := hk
      have hk2' : finE V k⁻¹ ∈ St β := by
        rw [map_inv]
        exact (St β).inv_mem hk2
      refine ⟨(GfC V).inv_mem hk1, hk2', ?_⟩
      have hd : ((detScal V β P c k⁻¹ : ℂˣ) : ℂ) * ((detScal V β P c k : ℂˣ) : ℂ) = 1 := by
        rw [← Units.val_mul, ← detScal_mul V β P c hk2' hk2, inv_mul_cancel, detScal_one, Units.val_one]
      have h1 : f = ((detScal V β P c k : ℂˣ) : ℂ) • ρ k⁻¹ f := by
        calc f = ρ (k⁻¹ * k) f := by rw [inv_mul_cancel, ρ.map_one, Module.End.one_apply]
          _ = _ := by rw [ρ.map_mul, Module.End.mul_apply, hk3, LinearMap.map_smul]
      calc ρ k⁻¹ f = (((detScal V β P c k⁻¹ : ℂˣ) : ℂ) * ((detScal V β P c k : ℂˣ) : ℂ)) • ρ k⁻¹ f := by
            rw [hd, one_smul]
        _ = _ := by rw [mul_smul, ← h1]

  have hev : ∀ᶠ s in Filter.atTop, detScal V β P c (γ s) = detScal V β P c g := by
    have hP : ∀ PP ∈ P, ∀ᶠ s in Filter.atTop, redFn β PP (finE V (γ s)) = redFn β PP (finE V g) := by
      intro PP hPP
      obtain ⟨hsp, _⟩ := hes PP hPP
      obtain ⟨hee, hec, v, ε, hv, hsum⟩ := hsp
      obtain ⟨hint, hres⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D (es PP) PP (hes PP hPP)
      have hfix : es PP * algebraMap (AF D.host.F) (AE D) ε = es PP := by
        rw [← hsum, mul_add, hee, hec, add_zero]
      filter_upwards [Filter.eventually_ge_atTop {v}] with s hsv
      have hvs : v ∈ s := Finset.singleton_subset_iff.mp hsv
      refine redFn_congr β PP ⟨toEAf D (es PP), hint⟩ hres (hgen (γ s) (hs s).1).2.1 hgS ?_
      intro i j
      have hij := (hs s).2 v hvs ε hv i j
      dsimp only
      rw [hfin, hfin, ← map_mul (toEAf D), ← map_mul (toEAf D), ← hfix, mul_assoc, mul_assoc, hij]
    filter_upwards [(Filter.eventually_all_finset P).2 hP] with s hs'
    unfold detScal
    exact Finset.prod_congr rfl fun PP hPP => by rw [hs' PP hPP]

  funext w
  have h1 : Filter.Tendsto (fun s => ρ (γ s) f w) Filter.atTop (nhds (ρ g f w)) :=
    ((hc w).tendsto g).comp hγ
  have h2 : Filter.Tendsto (fun s => ρ (γ s) f w) Filter.atTop
      (nhds ((((detScal V β P c g : ℂˣ) : ℂ) • f) w)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with s hs'
    rw [(hgen (γ s) (hs s).1).2.2, hs']
  exact tendsto_nhds_unique h1 h2
