-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.dual_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:15:08.479761+00:00
-- url     : https://prove2.me/submissions/b95cadc5-971e-490f-88da-5b1df255ce1c

import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Definitions.hex_c9.hex_96.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThetaSectionPointwiseNormSqEq
import Theorems.hex_9d.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_Ib_mem
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_af.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_I2_mem_IR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) (m : Fin (Module.finrank ℝ (IR I)) → ℤ) :
    ∃ γ ∈ X.L, ∀ i, (Hf γ ((Ib hI i : IR I) : Vsp X.dim)).im = m i := by
  haveI := IK_discrete hI
  haveI : IsZLattice ℝ (IK I) := ⟨IK_span⟩
  haveI := ZLattice.module_free ℝ (IK I)
  set e := Fintype.equivFinOfCardEq (α := Module.Free.ChooseBasisIndex ℤ (IK I))
    (n := Module.finrank ℝ (IR I)) (by rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ])
  set bZ := (Module.Free.chooseBasis ℤ (IK I)).reindex e with hbZ
  have hIb : ∀ i, (Ib hI i : IR I) = ((bZ i : IK I) : IR I) := fun i => by
    simp [Ib, bZ, Module.Basis.ofZLatticeBasis_apply]
    rfl
  let ψ : IK I →ₗ[ℤ] ℤ := bZ.constr ℤ (fun i => m i)
  let N : Submodule ℤ X.L := I.comap X.L.subtype
  have hsat : ∀ (k : ℤ) (x : X.L), k ≠ 0 → k • x ∈ N → x ∈ N := fun k x hk h =>
    hI.sat x x.2 k hk (by simpa [N] using h)
  let j : N →ₗ[ℤ] IK I :=
    { toFun := fun x => ⟨⟨((x : X.L) : Vsp X.dim), mem_IR x.2⟩, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨Ψ, hΨ⟩ := Col.extend_hom N hsat (ψ.comp j)
  obtain ⟨γ, hγ, hγΨ⟩ := X.perfect Ψ.toAddMonoidHom
  refine ⟨γ, hγ, fun i => ?_⟩
  let y : X.L := ⟨((Ib hI i : IR I) : Vsp X.dim), hI.le (Ib_mem hI i)⟩
  have hyN : y ∈ N := Ib_mem hI i
  have h1 := hγΨ y
  have h2 : Ψ y = m i := by
    have := hΨ ⟨y, hyN⟩
    simp only at this
    rw [this, LinearMap.comp_apply]
    have hj : j ⟨y, hyN⟩ = bZ i := by
      apply Subtype.ext; apply Subtype.ext
      show ((Ib hI i : IR I) : Vsp X.dim) = (((bZ i : IK I) : IR I) : Vsp X.dim)
      rw [hIb]
    rw [hj]
    simp [ψ]
  rw [← h1]
  simp [h2]
end ReciprocityTheory.ChartRestriction.G.I2.ZM
