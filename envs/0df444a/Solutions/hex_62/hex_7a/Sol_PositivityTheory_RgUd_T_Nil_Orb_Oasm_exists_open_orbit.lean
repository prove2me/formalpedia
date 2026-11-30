-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.Oasm.exists_open_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:00:41.083908+00:00
-- url     : https://prove2.me/submissions/e42218e9-5ae9-4caa-99cf-786820430390

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
import Theorems.hex_75.hex_be.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_isOpen_UU
import Theorems.hex_64.hex_f4.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_continuous_act
import Theorems.hex_b5.hex_81.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_isClosed_GzS
import Theorems.hex_a1.hex_d2.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_isClosed_diff_of
import Theorems.hex_25.hex_34.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_orb_subset_UU
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_1e.hex_14.Thm_GroundTheory_Automorphic_ContragredientTranspose_exists_isClosed_diff_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil Set Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Oasm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instT2k3
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instSCk3
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instSCM3
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
namespace PositivityTheory.RgUd.T.Nil.Orb.Oasm
theorem _root_.solution (T : Finset (Sp k n)) (hT : ∀ p ∈ T, p.2 ≠ 0) (D : Set (Sp k n)) (hD : IsClosed D)
    (hDinv : ∀ h ∈ Gz Z, ∀ q ∈ D, act h q ∈ D) (hcov : D ∩ UU ⊆ ⋃ p ∈ T, orb Z p) (hne : (D ∩ UU).Nonempty) :
    ∃ p₀ ∈ T, orb Z p₀ ⊆ D ∧ IsClosed (D \ orb Z p₀) := by
  letI := actU Z
  haveI : ContinuousSMul (GzS Z) (UU : Set (Sp k n)) :=
    ⟨Continuous.subtype_mk (continuous_act.comp (Continuous.prodMap
      (continuous_subtype_val : Continuous (fun g : GzS Z => (g : GL (Fin n) k))) continuous_subtype_val)) _⟩
  haveI : SecondCountableTopology (GL (Fin n) k) := inferInstance
  haveI : SigmaCompactSpace (GL (Fin n) k) := inferInstance
  haveI : SigmaCompactSpace (GzS Z) := isClosed_GzS.sigmaCompactSpace
  haveI : LocallyCompactSpace (UU : Set (Sp k n)) := isOpen_UU.locallyCompactSpace
  set Z' : Set (UU : Set (Sp k n)) := {u | u.1 ∈ D}
  have hZ' : IsClosed Z' := hD.preimage continuous_subtype_val
  obtain ⟨q₀, hq₀D, hq₀U⟩ := hne
  have hZne : Z'.Nonempty := ⟨⟨q₀, hq₀U⟩, hq₀D⟩
  have hinv : ∀ h : GzS Z, ∀ x ∈ Z', h • x ∈ Z' := fun h x hx => hDinv h.1 h.2 x.1 hx
  set s' : Set (UU : Set (Sp k n)) := {u | u.1 ∈ (T : Set (Sp k n))}
  have hs' : s'.Countable := (T.finite_toSet.preimage Subtype.val_injective.injOn).countable
  have orbit_eq : ∀ (u : (UU : Set (Sp k n))) (p : Sp k n) (hp : p.2 ≠ 0), u.1 ∈ orb Z p →
      MulAction.orbit (GzS Z) u = {v : (UU : Set (Sp k n)) | v.1 ∈ orb Z p} := by
    rintro u p hp ⟨g, hg, hgu⟩
    ext v
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.1 * g, (GzS Z).mul_mem h.2 hg, by rw [act_mul, hgu]; rfl⟩
    · rintro ⟨g', hg', hg'v⟩
      refine ⟨⟨g' * g⁻¹, (GzS Z).mul_mem hg' ((GzS Z).inv_mem hg)⟩, Subtype.ext ?_⟩
      show act (g' * g⁻¹) u.1 = v.1
      rw [← hgu, ← act_mul, mul_assoc, inv_mul_cancel, mul_one, hg'v]
  have hcov' : Z' ⊆ ⋃ x ∈ s', MulAction.orbit (GzS Z) x := by
    intro u hu
    obtain ⟨p, hpT, hup⟩ := Set.mem_iUnion₂.1 (hcov ⟨hu, u.2⟩)
    have hpU : p ∈ (UU : Set (Sp k n)) := hT p hpT
    refine Set.mem_iUnion₂.2 ⟨⟨p, hpU⟩, hpT, ?_⟩
    rw [orbit_eq ⟨p, hpU⟩ p (hT p hpT) ⟨1, (GzS Z).one_mem, act_one p⟩]
    exact hup
  obtain ⟨x₀, hx₀, hcl⟩ := GroundTheory.Automorphic.ContragredientTranspose.exists_isClosed_diff_orbit hZ' hZne hinv hs' hcov'
  obtain ⟨p₀, hp₀T, hx₀p⟩ := Set.mem_iUnion₂.1 (hcov ⟨hx₀, x₀.2⟩)
  have hO : orb Z p₀ ⊆ D := by
    rintro q ⟨g, hg, rfl⟩
    obtain ⟨g₀, hg₀, hg₀x⟩ := hx₀p
    have : act (g * g₀⁻¹) x₀.1 = act g p₀ := by
      rw [← hg₀x, ← act_mul, mul_assoc, inv_mul_cancel, mul_one]
    rw [← this]
    exact hDinv _ ((GzS Z).mul_mem hg ((GzS Z).inv_mem hg₀)) _ hx₀
  refine ⟨p₀, hp₀T, hO, isClosed_diff_of hD (orb_subset_UU (hT p₀ hp₀T)) ?_⟩
  rw [orbit_eq x₀ p₀ (hT p₀ hp₀T) hx₀p] at hcl
  exact hcl
end PositivityTheory.RgUd.T.Nil.Orb.Oasm
