-- Prove2me | solution 1 for GlobalTheory.St.G.stabK_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:55:54.367645+00:00
-- url     : https://prove2.me/submissions/ed126ab4-d794-426a-aeea-a33bc3e942f3

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_78.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinkUnique
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGram
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFacts
import Definitions.hex_d2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MiddleLatticeSelfDualAnisotropicPairingStatement
import Definitions.hex_63.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedColumnLatticeHasLevelAndDualGeneratorStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLattice
import Theorems.hex_d6.hex_cf.Thm_GlobalTheory_St_G_Stabk_carry
import Theorems.hex_fa.hex_4b.Thm_GlobalTheory_St_G_Stabk_crd_mem_L
import Theorems.hex_be.hex_d0.Thm_GlobalTheory_St_G_Stabk_dual_iff
import Theorems.hex_5a.hex_69.Thm_GlobalTheory_St_G_Stabk_gen_step
import Theorems.hex_a8.hex_76.Thm_GlobalTheory_St_G_Stabk_inv_dq
import Theorems.hex_7c.hex_64.Thm_GlobalTheory_St_G_Stabk_inv_stab
import Theorems.hex_22.hex_81.Thm_GlobalTheory_St_G_Stabk_key1
import Theorems.hex_c4.hex_63.Thm_GlobalTheory_St_G_Stabk_ratA_mem
import Theorems.hex_eb.hex_4c.Thm_GlobalTheory_St_G_Stabk_ratA_split
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_St_G_Stabk_smul_mem_subring
import Theorems.hex_98.hex_bc.Thm_GlobalTheory_St_G_Stabk_span_subring_ind
import Theorems.hex_0f.hex_59.Thm_GlobalTheory_T_adelicColumnLattice_eq_spanPart_transportedFrame
import Theorems.hex_1f.hex_22.Thm_GlobalTheory_T_transported_column_lattice_has_level_and_dual_generator
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G
open GlobalTheory.St.G.Stabk
theorem solution : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F)), RepF X wt ιA (h : X.B.I.Gf) y → ((h : X.B.I.Gf) ∈ X.B.I.Kset ↔ ((∀ x, x ∈ hat D.host.F (Mq wt) ↔ y.1.1 *ᵥ x ∈ hat D.host.F (Mq wt)) ∧ ∀ x, (∀ z ∈ hat D.host.F (Mq wt), hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) z x ∈ OAd D.host.F D.host.E) → (y.1.1 - 1) *ᵥ x ∈ hat D.host.F (Mq wt))) := by
  intro D X u wt ιA hw hι h y hr
  obtain ⟨hTL, x₀, hx₀, h1, d, hd, hdx, hdual⟩ := GlobalTheory.T.transported_column_lattice_has_level_and_dual_generator D X u wt hw
  obtain ⟨hembL, -, -, -, -, hrepAll⟩ := GlobalTheory.T.adelicColumnLattice_eq_spanPart_transportedFrame D X u wt ιA hw hι
  have hrep := hrepAll h y hr
  obtain ⟨Yi, hYYi, hYiY⟩ : ∃ Yi, y.1.1 * Yi = 1 ∧ Yi * y.1.1 = 1 :=
    ⟨_, Units.mul_inv y.1, Units.inv_mul y.1⟩
  have hK : (h : X.B.I.Gf) ∈ X.B.I.Kset ↔
      ∀ v, v ∈ X.B.I.Lf ↔ X.B.I.fmat (h : X.B.I.Gf) *ᵥ v ∈ X.B.I.Lf := Iff.rfl
  rw [hK]
  constructor
  · intro hKh
    have hS : ∀ x, x ∈ hat D.host.F (Mq wt) ↔ y.1.1 *ᵥ x ∈ hat D.host.F (Mq wt) := by
      intro x
      rw [hembL, hembL, ← hrep]
      exact hKh _
    refine ⟨hS, ?_⟩
    have hx₀L : ic X x₀ ∈ X.B.I.Lf := by
      have hx₀L0 : x₀ ∈ (VS D).L0 := by
        rw [X.Lam_split]
        exact (le_sup_right.trans le_sup_left : X.Lb ≤ _) hx₀
      exact Submodule.subset_span ⟨⟨X.crd x₀, crd_mem_L X hx₀L0⟩, rfl⟩
    have hdq : (y.1.1 - 1) *ᵥ ratA d ∈ hat D.host.F (Mq wt) := by
      rw [hembL, key1 hι h y.1.1 hrep d x₀ _ hdx]
      exact Submodule.sub_mem _ ((hKh _).1 hx₀L) hx₀L
    intro x hx
    have hxd := (dual_iff hTL x).2 hx
    refine span_subring_ind _ _ (fun x => (y.1.1 - 1) *ᵥ x ∈ hat D.host.F (Mq wt)) ?_ ?_ ?_ ?_ x hxd
    · simp
    · intro a b ha hb
      simpa [Matrix.mulVec_add] using Submodule.add_mem _ ha hb
    · intro a ha b hb
      simpa [Matrix.mulVec_smul] using smul_mem_subring _ ha hb
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨a, ha⟩ := hdual z hz
      have hAint : Formalism.UG.inclE (F := D.host.F) (Ad D.host.F) (a : D.host.E) ∈ OAd D.host.F D.host.E :=
        Subring.subset_closure (Or.inl ⟨⟨(a : D.host.E), ⟨a, rfl⟩⟩, rfl⟩)
      show (y.1.1 - 1) *ᵥ ratA z ∈ hat D.host.F (Mq wt)
      rw [ratA_split z d (a : D.host.E)]
      exact gen_step _ _ hAint (ratA_mem ha) ((hS _).1 (ratA_mem ha)) hdq
  · rintro ⟨hS, hdq⟩
    have hst : ∀ x ∈ hat D.host.F (Mq wt), y.1.1 *ᵥ x ∈ hat D.host.F (Mq wt) := fun x hx => (hS x).1 hx
    have hst' := inv_stab (hat D.host.F (Mq wt)) y.1.1 Yi hYYi hS
    have hq' : ∀ x, (∀ z ∈ hat D.host.F (Mq wt), hR (Formalism.L2.Forms.sigD D)
        (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) z x ∈ OAd D.host.F D.host.E) →
        (Yi - 1) *ᵥ x ∈ hat D.host.F (Mq wt) :=
      fun x hx => inv_dq (hat D.host.F (Mq wt)) y.1.1 Yi hYiY hst' (hdq x hx)
    have hinv : X.B.I.fmat ((h⁻¹ : Hfin X u) : X.B.I.Gf) * X.B.I.fmat (h : X.B.I.Gf) = 1 := by
      exact Units.inv_mul _
    have hrep' : ∀ x, X.B.I.fmat ((h⁻¹ : Hfin X u) : X.B.I.Gf) *ᵥ embA X wt ιA x =
        embA X wt ιA (Yi *ᵥ x) := by
      intro x
      have e1 : embA X wt ιA x = X.B.I.fmat (h : X.B.I.Gf) *ᵥ embA X wt ιA (Yi *ᵥ x) := by
        rw [hrep, Matrix.mulVec_mulVec, hYYi, Matrix.one_mulVec]
      rw [e1, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    intro v
    constructor
    · exact carry hw hι h y.1.1 hrep hst hdq v
    · intro hv
      have e2 : v = X.B.I.fmat ((h⁻¹ : Hfin X u) : X.B.I.Gf) *ᵥ (X.B.I.fmat (h : X.B.I.Gf) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      rw [e2]
      exact carry hw hι h⁻¹ Yi hrep' hst' hq' _ hv
