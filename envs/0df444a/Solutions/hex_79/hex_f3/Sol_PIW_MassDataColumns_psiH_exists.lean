-- Prove2me | solution 1 for PIW.MassDataColumns.psiH_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:31:22.885438+00:00
-- url     : https://prove2.me/submissions/fbcb69ce-a25d-4f0e-8106-edba2077803b

import Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
import Definitions.hex_22.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LeviEmbeddingBlock32
import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
import Theorems.hex_54.hex_a4.Thm_PIW_MassDataColumns_hEmbGL_val
import Theorems.hex_7e.hex_2e.Thm_PIW_MassDataColumns_hEmbGL_injective
import Theorems.hex_75.hex_f7.Thm_PIW_MassDataColumns_hEmb_sub_one_mem_iff
import Theorems.hex_cb.hex_ad.Thm_PIW_MassDataColumns_conj_sub_one_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (u : D.what₂.Word) (p : TypX X)
    (ψ : KvA X p.1 →* GL (Idx D.R.rS D.R.k) (MassDataIdxSteps.Op X p)) (c : GL (Idx D.R.rS D.R.k) (MassDataIdxSteps.Op X p))
    (hs : Function.Surjective ψ)
    (hk : ∀ x : KvA X p.1, (∀ i j, ((ψ x : Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (MassDataIdxSteps.Op X p)) - 1) i j ∈
      Ideal.span {((gOf p : ℕ) : MassDataIdxSteps.Op X p)}) ↔ (x : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) ∈ MassDataIdxSteps.KgX X p)
    (hH : ∀ x : KvA X p.1, (x : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) ∈ Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u) ↔
      c⁻¹ * ψ x * c ∈ (hEmbGL (A := MassDataIdxSteps.Op X p) D.R.rS D.R.k).range) :
    ∃ ψH : KvH X u p.1 →* GL (Fin D.R.k) (MassDataIdxSteps.Op X p), Function.Surjective ψH ∧
      (∀ x, hEmbGL D.R.rS D.R.k (ψH x) = c⁻¹ * ψ (inclH X u p x) * c) ∧
      ∀ x : KvH X u p.1, (∀ i j, ((ψH x : Matrix (Fin D.R.k) (Fin D.R.k) (MassDataIdxSteps.Op X p)) - 1) i j ∈
        Ideal.span {((gOf p : ℕ) : MassDataIdxSteps.Op X p)}) ↔ x ∈ KgH X u p := by
  let φ : KvH X u p.1 →* GL (Idx D.R.rS D.R.k) (MassDataIdxSteps.Op X p) :=
    (MulAut.conj c⁻¹).toMonoidHom.comp (ψ.comp (inclH X u p))
  have hφv : ∀ x, φ x = c⁻¹ * ψ (inclH X u p x) * c := fun x => by
    show c⁻¹ * ψ (inclH X u p x) * c⁻¹⁻¹ = _
    rw [inv_inv]
  have hφ : ∀ x, φ x ∈ (hEmbGL (A := MassDataIdxSteps.Op X p) D.R.rS D.R.k).range := fun x => by
    rw [hφv]
    exact (hH (inclH X u p x)).1 (x : Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)).2
  let e := MonoidHom.ofInjective (hEmbGL_injective (A := MassDataIdxSteps.Op X p) D.R.rS D.R.k)
  let ψH : KvH X u p.1 →* GL (Fin D.R.k) (MassDataIdxSteps.Op X p) :=
    e.symm.toMonoidHom.comp (φ.codRestrict _ hφ)
  have key : ∀ x, hEmbGL D.R.rS D.R.k (ψH x) = φ x := fun x => by
    rw [← MonoidHom.ofInjective_apply (hEmbGL_injective (A := MassDataIdxSteps.Op X p) D.R.rS D.R.k) (x := ψH x)]
    show ((e (e.symm ⟨φ x, hφ x⟩) : (hEmbGL D.R.rS D.R.k).range) : GL (Idx D.R.rS D.R.k) (MassDataIdxSteps.Op X p)) = φ x
    rw [MulEquiv.apply_symm_apply]
  refine ⟨ψH, fun B => ?_, fun x => by rw [key, hφv], fun x => ?_⟩
  · obtain ⟨x', hx'⟩ := hs (c * hEmbGL D.R.rS D.R.k B * c⁻¹)
    have hconj : c⁻¹ * ψ x' * c = hEmbGL D.R.rS D.R.k B := by rw [hx']; group
    have hxH : (x' : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) ∈
        Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u) := (hH x').2 ⟨B, hconj.symm⟩
    let x : KvH X u p.1 := ⟨⟨(x' : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J), hxH⟩, x'.2⟩
    refine ⟨x, hEmbGL_injective D.R.rS D.R.k ?_⟩
    rw [key, hφv]
    have : inclH X u p x = x' := rfl
    rw [this, hconj]
  · have h1 := hEmb_sub_one_mem_iff (A := MassDataIdxSteps.Op X p) D.R.rS D.R.k
      (Ideal.span {((gOf p : ℕ) : MassDataIdxSteps.Op X p)}) (ψH x : Matrix (Fin D.R.k) (Fin D.R.k) (MassDataIdxSteps.Op X p))
    rw [← h1, ← hEmbGL_val, key, hφv, Units.val_mul, Units.val_mul, conj_sub_one_mem_iff, hk]
    rfl
end PIW.MassDataColumns
