-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.rho_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:17:09.791848+00:00
-- url     : https://prove2.me/submissions/14609449-a322-4c18-9066-b422dd1314aa

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Theorems.hex_96.hex_67.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isFrobPow
import Theorems.hex_6d.hex_d3.Thm_WeilConjectures_TraceFormula_Finiteness_frob_appTop_spec
import Theorems.hex_8c.hex_e9.Thm_WeilConjectures_TraceFormula_Finiteness_isIso_relFrob

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.rho_pow_mem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

section Sandwich

variable {N : ℕ}
  {X X' : Scheme.{0}}
  (g : X' ⟶ X)
  (fX : X ⟶ Spec (.of (ZMod p)))
  (k : X ⟶ X')
  {FX' : X' ⟶ X'}
  (hFX' : IsFrobPow p N (g ≫ fX) FX')
  (hk' : g ≫ k = FX')
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

include hFX' hk' in

/-- High powers come from the base -/
theorem _root_.solution (y : OSh s') : ∃ x : OSh (s' ≫ g), rho g s' x = y ^ p ^ N := by
  obtain ⟨C, e', he', ψ, h, c, rfl⟩ := exists_ιR s' y
  have : Nontrivial C := ψ.hom.domain_nontrivial
  obtain ⟨FW, hFW⟩ := exists_isFrobPow p N (e' ≫ g ≫ fX)
  have hRW := isIso_relFrob e' hFW hFX'
  set RW := (pullback.lift FW e' (frob_naturality e' rfl hFW hFX') : Spec C ⟶ pullback e' FX')
  have hRfst : RW ≫ pullback.fst e' FX' = FW := pullback.lift_fst _ _ _
  have hRsnd : RW ≫ pullback.snd e' FX' = e' := pullback.lift_snd _ _ _
  let w : Spec (.of Ω) ⟶ Spec C := Spec.map ψ
  have hv : (w ≫ FW) ≫ e' = (s' ≫ g) ≫ k := by
    rw [Category.assoc, frob_naturality e' rfl hFW hFX', ← Category.assoc, h, Category.assoc,
      hk']
  have hsk : Etale (pullback.snd e' k) := MorphismProperty.pullback_snd _ _ he'
  let VE : X.Etale := MorphismProperty.Over.mk ⊤ (pullback.snd e' k) hsk
  let VN : Nbhd (s' ≫ g) :=
    ⟨VE, Over.homMk (pullback.lift (w ≫ FW) (s' ≫ g) hv) (pullback.lift_snd _ _ _)⟩
  let u : Γ(VE.left, ⊤) := (pullback.fst e' k).appTop ((Scheme.ΓSpecIso C).inv c)
  refine ⟨colimit.ι (shDiagram (s' ≫ g)) (op VN) u, ?_⟩

  have hα : (pullback.fst (pullback.snd e' k) g ≫ pullback.fst e' k) ≫ e' =
      pullback.snd (pullback.snd e' k) g ≫ FX' := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, hk']
  let α : pullback (pullback.snd e' k) g ⟶ pullback e' FX' := pullback.lift _ _ hα
  let φ := α ≫ inv RW
  have hφe : φ ≫ e' = pullback.snd (pullback.snd e' k) g := by
    have hi : inv RW ≫ e' = pullback.snd e' FX' := by rw [IsIso.inv_comp_eq, hRsnd]
    change (α ≫ inv RW) ≫ e' = _
    rw [Category.assoc, hi]
    exact pullback.lift_snd _ _ _
  have hφF : φ ≫ FW = pullback.fst (pullback.snd e' k) g ≫ pullback.fst e' k := by
    have hi : inv RW ≫ FW = pullback.fst e' FX' := by rw [IsIso.inv_comp_eq, hRfst]
    change (α ≫ inv RW) ≫ FW = _
    rw [Category.assoc, hi]
    exact pullback.lift_fst _ _ _
  let φN : (bcN g s').obj VN ⟶ specNbhd s' C e' ψ h :=
    ⟨MorphismProperty.Over.homMk φ hφe trivial, by
      refine Over.OverMorphism.ext ?_
      change pullback.lift (pullback.lift (w ≫ FW) (s' ≫ g) hv) s' _ ≫ φ = Spec.map ψ
      rw [← cancel_mono RW]
      change pullback.lift (pullback.lift (w ≫ FW) (s' ≫ g) hv) s' _ ≫ α ≫ inv RW ≫ RW = w ≫ RW
      rw [IsIso.inv_hom_id, Category.comp_id]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, hRfst, ← Category.assoc,
          pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc, hRsnd]
        exact h.symm⟩
  have e2 := ConcreteCategory.congr_hom (ι_rho g s' VN) u
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e2
  refine e2.trans ?_
  have hw := colimit.w_apply (shDiagram s') φN.op ((Scheme.ΓSpecIso C).inv c ^ p ^ N)
  refine Eq.trans ?_ (hw.trans ?_)
  · congr 1
    change (bcFst g s' VN).appTop ((pullback.fst e' k).appTop _) =
      φ.appTop ((Scheme.ΓSpecIso C).inv c ^ p ^ N)
    have e3 : (pullback.fst (pullback.snd e' k) g ≫ pullback.fst e' k).appTop
        ((Scheme.ΓSpecIso C).inv c) = φ.appTop ((Scheme.ΓSpecIso C).inv c ^ p ^ N) := by
      rw [← hφF, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, frob_appTop_spec hFW, map_pow]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at e3
    exact e3
  · change _ = (colimit.ι (shDiagram s') (op (specNbhd s' C e' ψ h))
      ((Scheme.ΓSpecIso C).inv c)) ^ p ^ N
    simp only [map_pow]

end Sandwich

section Main

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

end Main

end WeilConjectures.TraceFormula.Finiteness
end

end
