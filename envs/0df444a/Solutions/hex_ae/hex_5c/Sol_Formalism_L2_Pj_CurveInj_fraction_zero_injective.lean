-- Prove2me | solution 1 for Formalism.L2.Pj.CurveInj.fraction_zero_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:41:02.434688+00:00
-- url     : https://prove2.me/submissions/1ff97d84-d159-44d1-b6b2-2e051f817e9e

import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Theorems.hex_3d.hex_9d.Thm_Formalism_L2_Pj_CurveInj_vw_inj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_81.hex_43.Thm_Formalism_L2_Pj_phiZ_apply
import Theorems.hex_2b.hex_68.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_frac_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open Formalism.L2.Pj.CurveInj
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {ι : Type} (Ω : ι → Type) [∀ Z, CommRing (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)]
  (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z)
namespace Formalism.L2.Pj.CurveInj
theorem _root_.solution [Finite ι] {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
    (hinj : ∀ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), (∀ Z, gF Z (X.inc u F) = 0) → F = 0)
    (f : ↥(Frac0 X la w)) (hf : ∀ Z, phiZ X la N (Ω Z) (gF Z) w f = 0) : f = 0 := by
  classical
  cases nonempty_fintype ι
  obtain ⟨k, g, hg, hfg⟩ := (mem_Hfr X la w).1 ((mem_Frac0 X la w).1 f.2)
  have hZ : ∀ Z, ∃ n : ℕ, rzMap X la N (Ω Z) (gF Z) (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec X la w 0 ^ n * g) = 0 := by
    intro Z
    have h1 := hf Z
    rw [phiZ_apply, hfg, frac_apply, map_mul, map_pow] at h1
    have hu : IsUnit (lwZ X la N (Ω Z) (gF Z) w (w0inv X la w)) := by
      refine IsUnit.of_mul_eq_one (lwZ X la N (Ω Z) (gF Z) w (algebraMap (Rp X la N) (Lw X la w) (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec X la w 0))) ?_
      rw [← map_mul, mul_comm, section_mul_inverse_eq_one, map_one]
    rw [(hu.pow k).mul_left_eq_zero, lwZ_alg,
      IsLocalization.map_eq_zero_iff (Submonoid.powers (rzMap X la N (Ω Z) (gF Z) (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec X la w 0)))] at h1
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := h1
    exact ⟨n, by rw [map_mul, map_pow]; exact hn⟩
  choose n hn using hZ
  have hM : ∀ Z, rzMap X la N (Ω Z) (gF Z) (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec X la w 0 ^ (Finset.univ.sup n) * g) = 0 := by
    intro Z
    have hle : n Z ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ Z)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul, hn Z, mul_zero]
  have h0 := vw_inj X la N Ω gF _ (hinj _) (sec_pow_mul_mem X la w 0 (wt0 D j) k (Finset.univ.sup n) hg) hM
  apply Subtype.ext
  show (f : Lw X la w) = 0
  rw [hfg, frac_eq_zero_iff]
  exact ⟨_, h0⟩
end Formalism.L2.Pj.CurveInj
