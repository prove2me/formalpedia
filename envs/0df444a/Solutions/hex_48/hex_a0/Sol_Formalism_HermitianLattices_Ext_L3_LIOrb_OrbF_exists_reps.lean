-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.OrbF.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:59:39.707038+00:00
-- url     : https://prove2.me/submissions/b5485520-8ba4-40c5-90de-6ca9ae8450fe

import Definitions.hex_11.hex_71.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExtHomInjective
import Definitions.hex_f1.hex_8b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsGlobalOfFibLocNeZero
import Definitions.hex_69.hex_72.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomMapOfEq
import Definitions.hex_97.hex_51.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ConjMemAutSub
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module Filter
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LIOrb Formalism.HermitianLattices.Ext.L3.LIOrb.OrbF
namespace Formalism.HermitianLattices.Ext.L3.LIOrb.OrbF
theorem _root_.solution {X : Type*} (r : X → X → Prop) (hr : Equivalence r) (A X₀ : Set X)
    (hfin : X₀.Finite) (hcov : ∀ x ∈ A, ∃ t ∈ X₀, r t x) :
    ∃ R : Finset X, (∀ t ∈ R, t ∈ X₀) ∧ ∀ x ∈ A, ∃! t, t ∈ R ∧ r t x := by
  classical
  let s : Setoid X := ⟨r, hr⟩
  let pick : Quotient s → X := fun c =>
    if H : ∃ t ∈ X₀, Quotient.mk s t = c then H.choose else Quotient.out c
  have hp1 : ∀ x ∈ X₀, pick (Quotient.mk s x) ∈ X₀ ∧
      Quotient.mk s (pick (Quotient.mk s x)) = Quotient.mk s x := by
    intro x hx
    have H : ∃ t ∈ X₀, Quotient.mk s t = Quotient.mk s x := ⟨x, hx, rfl⟩
    simp only [pick, dif_pos H]
    exact H.choose_spec
  refine ⟨hfin.toFinset.image (fun x => pick (Quotient.mk s x)), ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact (hp1 x (hfin.mem_toFinset.mp hx)).1
  · intro x hx
    obtain ⟨t₀, ht₀, h0⟩ := hcov x hx
    refine ⟨pick (Quotient.mk s t₀),
      ⟨Finset.mem_image.mpr ⟨t₀, hfin.mem_toFinset.mpr ht₀, rfl⟩, ?_⟩, ?_⟩
    · exact hr.trans (Quotient.exact (hp1 t₀ ht₀).2) h0
    · rintro t' ⟨ht', h1⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp ht'
      have e1 := (hp1 x' (hfin.mem_toFinset.mp hx')).2
      have e2 : Quotient.mk s x' = Quotient.mk s t₀ := by
        rw [← e1]
        exact Quotient.sound (hr.trans h1 (hr.symm h0))
      rw [e2]
end Formalism.HermitianLattices.Ext.L3.LIOrb.OrbF
