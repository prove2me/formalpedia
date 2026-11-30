-- Prove2me | solution 1 for GlobalTheory.Mem.NormOneIdeal.relDet_eq_of_pinned
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:18:39.843794+00:00
-- url     : https://prove2.me/submissions/2b79849c-f2d7-4f95-a8d1-8bfbb7279b1b

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_b0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubSelfDual
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanValuationLe
import Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
import Theorems.hex_07.hex_92.Thm_GlobalTheory_Mem_NormOneIdeal_coe_eq_of_pow
import Theorems.hex_c8.hex_1d.Thm_GlobalTheory_Mem_NormOneIdeal_detFI_ne_zero
import Theorems.hex_20.hex_0b.Thm_GlobalTheory_Mem_NormOneIdeal_val_eq_pow
import Theorems.hex_8d.hex_ea.Thm_GlobalTheory_Mem_NormOneIdeal_detId_eq
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_13.hex_80.Thm_Formalism_MainNotions_GL3Theta_idl_pow
import Theorems.hex_c5.hex_16.Thm_Formalism_MainNotions_GL3Theta_powRatAll_of
import Theorems.hex_7f.hex_7f.Thm_GlobalTheory_KernelScalarUnit_normOne_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.DetOrd WithZero
open scoped nonZeroDivisors TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormOneIdeal
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Herm Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.NormOneIdeal
theorem _root_.solution (D : D7) (idl : D.Dt ⧸ D.UO → IdE D) (hp : RelDetPinned D idl)
    (hc : Formalism.BasicNotions.CMData D.host.F D.host.E) (dt : unitaryOneFiniteAdeles hc →* D.Dt)
    (hker : ∀ x : unitaryOneFiniteAdeles hc, dt x = 1 → (x : GL (Fin 1) (D.host.E ⊗[D.host.F] Af D.host.F)) ∈ IntegralUnitGroup hc)
    (hUO : D.UO = ((IntegralUnitGroup hc).subgroupOf (unitaryOneFiniteAdeles hc)).map dt)
    (hrat : ∀ (z : unitary D.host.E) (x : unitaryOneFiniteAdeles hc),
      Matrix.GeneralLinearGroup.det (x : GL (Fin 1) (D.host.E ⊗[D.host.F] Af D.host.F)) = unitaryOneRationalAdele D.host.F z →
      D.e1Dt z = dt x)
    {N : ℕ} (L L' : SDLat D.host.E N) (g : GL (Fin N) (D.host.E ⊗[D.host.F] Af D.host.F)) (x : unitaryOneFiniteAdeles hc)
    (hg : Carries g L.1 L'.1) (hx : IsDetOf hc x g) : D.relDet N L L' = QuotientGroup.mk (dt x) := by
  obtain ⟨h, z, hh, k, hk, e⟩ := Formalism.MainNotions.GL3Theta.powRatAll_of D idl hp (GlobalTheory.KernelScalarUnit.normOne_pow D) (dt x)
  obtain ⟨hinj, hN, hmul, hz, hdet⟩ := hp
  have e' : (QuotientGroup.mk (dt x) : D.Dt ⧸ D.UO) ^ h = QuotientGroup.mk (D.e1Dt z) := by
    rw [← QuotientGroup.mk_pow, e, QuotientGroup.mk_mul_of_mem _ hk]
  obtain ⟨𝔟, -, hb⟩ := (hN _).2 ⟨QuotientGroup.mk (dt x), rfl⟩
  have hJz : idl (QuotientGroup.mk (dt x)) ^ h = Submodule.span (𝓞 D.host.E) {(z : D.host.E)} := by
    obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
    rw [← hz, ← e', Formalism.MainNotions.GL3Theta.idl_pow hmul]
  have hz0 : (z : D.host.E) ≠ 0 := right_ne_zero_of_mul_eq_one z.2.1
  refine hinj ((hdet N L L').trans ((detId_eq D L L').trans ?_))
  exact coe_eq_of_pow hb
    (mul_ne_zero (detFI_ne_zero L'.2.1 L'.2.2.1) (inv_ne_zero (detFI_ne_zero L.2.1 L.2.2.1))) hz0 hh hJz
    (val_eq_pow hc dt hker hUO hk (hrat z) e L.2.1 L.2.2.1 L'.2.1 L'.2.2.1 hg hx)
end GlobalTheory.Mem.NormOneIdeal
