-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.BallD.lat_span
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:39:39.200938+00:00
-- url     : https://prove2.me/submissions/0e0ed37c-19e2-43ea-bd93-02a0240c9bfa

import Definitions.hex_df.hex_95.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_DiscreteTopologyOfZsmul
import Definitions.hex_89.hex_3c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_VolumeNormSqLeOne
import Definitions.hex_cf.hex_f4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FundamentalDomainPiBasis
import Definitions.hex_84.hex_35.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsOrthBasisMem
import Definitions.hex_27.hex_55.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CovolumeIntegerLatticeEq
import Definitions.hex_1b.hex_a5.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MeasurableSetBallSet
import Theorems.hex_e9.hex_49.Thm_Formalism_HermitianLattices_Ext_L3_BallD_emb_apply
import Theorems.hex_f1.hex_48.Thm_Formalism_HermitianLattices_Ext_L3_BallD_mem_lat
import Theorems.hex_c2.hex_48.Thm_Formalism_HermitianLattices_Ext_L3_BallC_mem_span_piBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Module Pointwise
open scoped Classical
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.BallD
open BallB BallC
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [StarRing K]
namespace Formalism.HermitianLattices.Ext.L3.BallD
theorem _root_.solution (b : Basis (Fin (finrank K V)) K V) :
    lat b (Submodule.span (𝓞 K) (Set.range b)) =
      Submodule.span ℤ (Set.range (piBasis K (Fin (finrank K V)))) := by
  ext y
  rw [mem_span_piBasis, mem_lat]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    obtain ⟨a, ha⟩ := (b.mem_span_iff_repr_mem (𝓞 K) x).1 hx i
    exact ⟨a, by rw [ha]; rfl⟩
  · intro hy
    choose a ha using hy
    have hr : ∀ i, b.repr (b.equivFun.symm fun i => algebraMap (𝓞 K) K (a i)) i =
        algebraMap (𝓞 K) K (a i) := by
      intro i
      rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    refine ⟨b.equivFun.symm fun i => algebraMap (𝓞 K) K (a i),
      (b.mem_span_iff_repr_mem (𝓞 K) _).2 fun i => ⟨a i, (hr i).symm⟩, funext fun i => ?_⟩
    rw [emb_apply, hr, ha]
end Formalism.HermitianLattices.Ext.L3.BallD
