-- Prove2me | solution 1 for HKOT23.BHH.wordTensorJoin_tensorVector
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:32.371036+00:00
-- url     : https://prove2.me/submissions/4057d66e-303b-462e-927c-7479150125dd

import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH







theorem wordTensorJoin_tmul {I : Type*} [Fintype I] [DecidableEq I] (n m : ℕ)
    (v : EuclideanSpace ℂ (Fin n → I)) (w : EuclideanSpace ℂ (Fin m → I))
    (x : Fin (n+m) → I) :
    (wordTensorJoin n m (v ⊗ₜ[ℂ] w)).ofLp x=
      v.ofLp (fun i => x (Fin.castAdd m i))*w.ofLp (fun j => x (Fin.natAdd n j)) := by
  simp only [wordTensorJoin,OrthonormalBasis.repr_apply_apply,OrthonormalBasis.reindex_apply,
    OrthonormalBasis.tensorProduct_apply',Fin.appendEquiv_symm_apply,
    EuclideanSpace.basisFun_apply,TensorProduct.inner_tmul,EuclideanSpace.inner_single_left,
    map_one,one_mul]



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (v : EuclideanSpace ℂ I) (n m : ℕ) :
    HKOT23.BHH.wordTensorJoin n m (HKOT23.BHH.tensorVector v n ⊗ₜ[ℂ] HKOT23.BHH.tensorVector v m)=HKOT23.BHH.tensorVector v (n+m) := by
  ext x
  rw [HKOT23.BHH.wordTensorJoin_tmul]
  change (∏ i : Fin n,v.ofLp (x (Fin.castAdd m i)))*
    (∏ j : Fin m,v.ofLp (x (Fin.natAdd n j)))=∏ k : Fin (n+m),v.ofLp (x k)
  exact (Fin.prod_univ_add (fun k : Fin (n+m) => v.ofLp (x k))).symm
