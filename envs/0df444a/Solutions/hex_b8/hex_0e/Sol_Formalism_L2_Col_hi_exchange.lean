-- Prove2me | solution 1 for Formalism.L2.Col.hi_exchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:49:55.154456+00:00
-- url     : https://prove2.me/submissions/ac16c249-1d22-4d7a-b830-4cb2780aaf3f

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_74.hex_63.Thm_Formalism_L2_Col_Deco_Ok_replN
import Theorems.hex_4c.hex_5c.Thm_Formalism_L2_Col_HiRel_of_ideal
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ff.hex_15.Thm_Formalism_L2_Col_hiCorner_lattice
import Theorems.hex_8f.hex_27.Thm_Formalism_L2_Col_hiCorner_rel
import Theorems.hex_30.hex_aa.Thm_Formalism_L2_Col_hiCorner_unimodular
import Theorems.hex_c4.hex_43.Thm_Formalism_L2_Col_hi_exists_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {I J : Ideal (𝓞 E)} (hIJ : I ⊔ J = ⊤) (hJc : HiConj J) (hI0 : I ≠ ⊥) (hJ0 : J ≠ ⊥)
    {Rx Ry : Submodule (𝓞 E) (Sp E n) → Submodule (𝓞 E) (Sp E n) → Prop} (hx : HiBd I Rx) (hy : HiBd J Ry)
    (px : HiPar Rx) (py : HiPar Ry)
    (sT : ∀ N N', Ry N N' → ∀ R : ST, SameAt R.1 N N') (sG : ∀ N N', Ry N N' → ∀ w : SG, SameAt w.1 N N')
    {d e f : DecoSet E n ST SG} (h1 : Rx d.1.N e.1.N) (h2 : Ry e.1.N f.1.N) :
    ∃ e' : DecoSet E n ST SG, Ry d.1.N e'.1.N ∧ Rx e'.1.N f.1.N ∧ e'.1.f = d.1.f ∧ e'.1.be = d.1.be := by
  obtain ⟨α, hα, β, hβ, hab, hαc, hβc⟩ := hi_exists_conj hJc hIJ
  have rNe : HiRel α d.1.N e.1.N := HiRel.of_ideal (hx _ _ h1).1 (hx _ _ h1).2 hα
  have reM : HiRel β e.1.N f.1.N := HiRel.of_ideal (hy _ _ h2).1 (hy _ _ h2).2 hβ
  obtain ⟨rN, rM⟩ := hiCorner_rel rNe reM
  set C := hiCorner α β f.1.N d.1.N with hC
  obtain ⟨i, hi, hi0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  have hl : Submodule.IsLattice E C :=
    hiCorner_lattice hab d.2.lat f.2.lat hi0 hj0 (fun x hx' => (hx _ _ h1).1 (Submodule.smul_mem_smul hi hx'))
      (fun y hy' => (hy _ _ h2).1 (Submodule.smul_mem_smul hj hy'))
  have hu : IsUnimodular (hStd E n) C := hiCorner_unimodular hab hαc hβc d.2.uni f.2.uni rNe reM
  have hba : β + α = 1 := by rw [add_comm]; exact hab
  have hyC : Ry d.1.N C := py α β e.1.N d.1.N f.1.N C hab rNe.symm rM.symm reM rN h2
  have hxC : Rx C f.1.N := px β α d.1.N C e.1.N f.1.N hba rN reM rNe rM h1
  refine ⟨⟨{ N := C, f := d.1.f, be := d.1.be },
    d.2.replN hl hu (fun R => sT _ _ hyC R) (fun w => sG _ _ hyC w)⟩, hyC, hxC, rfl, rfl⟩
end Formalism.L2.Col
