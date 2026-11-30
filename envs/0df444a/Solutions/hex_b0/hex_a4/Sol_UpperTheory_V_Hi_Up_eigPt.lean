-- Prove2me | solution 1 for UpperTheory.V.Hi.Up.eigPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:35:22.578983+00:00
-- url     : https://prove2.me/submissions/ca7db0e4-dc39-4aa5-a706-2cad022ed413

import Definitions.hex_82.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeCommRing
import Definitions.hex_b1.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_HeckeRestr
import Definitions.hex_32.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_HeckeModel
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_9a.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_EigChar
import Theorems.hex_d6.hex_e2.Thm_UpperTheory_V_Hi_Up_eigChar
import Theorems.hex_59.hex_02.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_heckeModel
import Theorems.hex_2c.hex_f8.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_heckeRestr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Hi Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up
namespace UpperTheory.V.Hi.Up
theorem _root_.solution {l : ℕ} [Fact l.Prime] {A M ι E : Type} [CommRing A] [IsCNL A] [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module ℂ E]
    (Y : Submodule A M) [Module.Finite A Y] [Module.Free A Y] (op : ι → Module.End A M) (hC : CommOn Y op)
    (e : PadicAlgCl l ≃+* ℂ) (x : A →+* PadicAlgCl l) (hx1 : ∀ b, ‖x b‖ ≤ 1) (hx2 : ∀ b ∈ maximalIdeal A, ‖x b‖ < 1)
    (sp : M → E) (hadd : ∀ f ∈ Y, ∀ f' ∈ Y, sp (f + f') = sp f + sp f')
    (hsmul : ∀ f ∈ Y, ∀ b : A, sp (b • f) = e (x b) • sp f)
    (hind : ∀ (κ : Type) (b : Module.Basis κ A Y), LinearIndependent ℂ fun i => sp (b i))
    (opC : ι → Module.End ℂ E) (hop : ∀ i, ∀ f ∈ Y, sp (op i f) = opC i (sp f))
    (F : E) (hF : F ∈ Submodule.span ℂ (sp '' Y)) (h0 : F ≠ 0) (μ : ι → ℂ) (hμ : ∀ i, opC i F = μ i • F)
    (a : ι → A) (ha : ∀ i, ‖e.symm (μ i) - x (a i)‖ < 1) [Fact (CommOn (locPart Y op a) op)] :
    locPart Y op a ≠ ⊥ ∧ ∃ y : heckeAlg (locPart Y op a) op →+* PadicAlgCl l,
      (∀ b, y (algebraMap A _ b) = x b) ∧ ∀ i, e (y (heckeGen _ op i)) = μ i := by
  obtain ⟨T, _, _, j, t, hj, hr, ht, hgen, -⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.heckeModel A M ι Y op hC
  obtain ⟨χ, h1, h2⟩ := eigChar Y op j t ht hgen (e.toRingHom.comp x) sp hadd hsmul hind opC hop F hF h0 μ hμ
  let χ' : T →+* PadicAlgCl l := e.symm.toRingHom.comp χ
  have h1' : ∀ b, χ' (algebraMap A T b) = x b := fun b => by
    change e.symm (χ _) = _
    rw [h1]; exact e.symm_apply_apply _
  have h2' : ∀ i, χ' (t i) = e.symm (μ i) := fun i => congrArg e.symm (h2 i)
  have hmem : ∀ u, χ' u ∈ Valued.integer (PadicAlgCl l) := by
    intro u
    have hu : u ∈ Algebra.adjoin A (Set.range t) := hgen ▸ Algebra.mem_top
    induction hu using Algebra.adjoin_induction with
    | mem x' hx =>
      obtain ⟨i, rfl⟩ := hx
      have : χ' (t i) = (e.symm (μ i) - x (a i)) + x (a i) := by rw [h2']; ring
      rw [this]
      exact add_mem (Valued.integer.mem_iff.2 (ha i).le) (Valued.integer.mem_iff.2 (hx1 _))
    | algebraMap r => rw [h1']; exact Valued.integer.mem_iff.2 (hx1 _)
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  haveI : IsLocalRing (Valued.integer (PadicAlgCl l)) :=
    inferInstanceAs (IsLocalRing (Valued.v (R := PadicAlgCl l)).valuationSubring)
  have hm : ∀ z : Valued.integer (PadicAlgCl l), ‖(z : PadicAlgCl l)‖ < 1 → z ∈ maximalIdeal _ := fun z hz hu =>
    hz.ne (Valued.integer.isUnit_iff_norm_eq_one.1 hu)
  obtain ⟨r, -, hr2, hr3⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.heckeRestr A M ι Y op a hC T (heckeAlg (locPart Y op a) op) j
    (Subalgebra.val _) hj hr Subtype.val_injective (Subalgebra.range_val _)
  obtain ⟨hne, x', hx'⟩ := hr3 (Valued.integer (PadicAlgCl l)) (χ'.codRestrict _ hmem)
    (fun c hc => hm _ (by
      change ‖χ' _‖ < 1
      rw [h1']; exact hx2 c hc))
    (fun i s hs => hm _ (by
      have : s = t i := hj (LinearMap.ext fun y => Subtype.ext ((hs y).trans (ht i y).symm))
      change ‖χ' _ - χ' _‖ < 1
      rw [this, h1', h2']; exact ha i))
  have hx'' : ∀ u, (x' (r u) : PadicAlgCl l) = χ' u := fun u => congrArg Subtype.val (RingHom.congr_fun hx' u)
  refine ⟨hne, (Subring.subtype _).comp x', fun b => ?_, fun i => ?_⟩
  · rw [← r.commutes, ← h1']; exact hx'' _
  · have : r (t i) = heckeGen _ op i :=
      Subtype.ext (LinearMap.ext fun y => Subtype.ext ((hr2 (t i) y).trans (ht i _)))
    rw [← this]
    change e (x' (r (t i)) : PadicAlgCl l) = _
    rw [hx'', h2']; exact e.apply_symm_apply _
end UpperTheory.V.Hi.Up
