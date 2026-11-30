-- Prove2me | solution 1 for ThreeSumFuture.dense_distinct_wordram
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T10:06:28.744859+00:00
-- url     : https://prove2.me/submissions/6625be5a-27da-4dee-b3fe-2f685d12a402

import Definitions.hex_73.hex_d8.Def_Submission_Weighted_Global_TernaryFastProgramResources
import Definitions.hex_00.hex_49.Def_Submission_Weighted_Global_TernaryFastProgramBudget
import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
import Definitions.hex_c6.hex_03.Def_Submission_ThreeSum_LightArgumentTable
import Definitions.hex_41.hex_26.Def_ThreeSumFuture_GroupedMomentReport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Theorems.hex_4c.hex_19.Thm_ThreeSumFuture_light_physical_singleton_report
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_03.hex_88.Thm_Light_Ends_callToThen
import Theorems.hex_87.hex_4e.Thm_Light_Ends_seqSelf
import Theorems.hex_4f.hex_fd.Thm_Light_Ends_skip
import Theorems.hex_91.hex_80.Thm_Light_Ends_skipLast
import Theorems.hex_5c.hex_56.Thm_Light_Ends_seqAssoc
import Theorems.hex_f3.hex_a8.Thm_Light_Ends_skipThen
import Theorems.hex_1a.hex_5f.Thm_ThreeSum_StageBounds_PowerBound_const
import Theorems.hex_04.hex_00.Thm_ThreeSum_StageBounds_PowerBound_mul
import Theorems.hex_96.hex_a5.Thm_ThreeSum_StageBounds_PowerBound_mono_exponent
import Theorems.hex_bf.hex_d6.Thm_ThreeSum_ColorClassLists_length_classList_le
import Theorems.hex_c5.hex_4f.Thm_ThreeSum_ColorClassLists_mem_negClassList
import Theorems.hex_d2.hex_4c.Thm_ThreeSum_Coloring_mem_negValues
import Theorems.hex_85.hex_b7.Thm_ThreeSumFuture_buffered_moment_report_sound
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification
import Theorems.hex_25.hex_d0.Thm_ThreeSum_WeightedGlobalFastProgramResources_meets_of_color
import Theorems.hex_8e.hex_0d.Thm_ThreeSum_WeightedGlobalFastProgramResources_polyNeed
import Theorems.hex_45.hex_80.Thm_ThreeSum_WeightedGlobalFastProgramBudget_full
import Theorems.hex_0c.hex_46.Thm_ThreeSum_TernarySolverEndBridge_hybrid_solves
import Theorems.hex_8f.hex_ad.Thm_ThreeSum_TernarySolverEndBridge_hybrid_polyNeed
import Theorems.hex_bc.hex_d0.Thm_ThreeSum_TernaryHybridCosts_timeUpTo_eventually
import Theorems.hex_45.hex_af.Thm_ThreeSum_WeightedGlobalCoverScale_outputSize_ge_sixteen
import Theorems.hex_58.hex_a3.Thm_ThreeSumFuture_light_colored_dense_occupancy
import Theorems.hex_95.hex_58.Thm_ThreeSum_TernaryEndBridge_solvedAt_of_solves

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

attribute [local simp] Light.toNat_natCast_add_natCast

namespace ThreeSumFuture.OccupancyAssembly
open Light ThreeSum GroupedMomentReport
open scoped BigOperators

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def reportWorks (write : ℕ) (stmt : Stmt) : Prop :=
  ∀ {P : Program} {entry depth ta ca dst : ℕ} {lim : Limits},
    P[entry]?=some stmt → P[write]?=some (LightArgumentTable.stores 0 4) →
    ∀ (left right targets : List ℤ) (initial : ℕ → ℤ) (z : ℕ → ℤ) (c : ℕ → ℕ),
    (∀ i : Fin targets.length, z i=targets.get i) →
    (∀ i : Fin targets.length, 0<c i ↔ pairHit left right (targets.get i)) →
    (lim.space:ℤ)≤lim.word → depth<lim.depth → (4:ℤ)≤lim.word →
    (ta+targets.length≤dst ∨ dst+1+4*targets.length≤ta) →
    (ca+targets.length≤dst ∨ dst+1+4*targets.length≤ca) →
    ta+targets.length≤lim.space → ca+targets.length≤lim.space →
    dst+1+4*targets.length≤lim.space →
    (∀ j<targets.length, initial (ta+j)=z j) →
    (∀ j<targets.length, initial (ca+j)=(c j:ℤ)) →
    (∀ j<targets.length, |z j|≤lim.word) →
    (∀ j<targets.length, (c j:ℤ)≤lim.word) →
    (∀ j<targets.length, |(c j:ℤ)*z j|≤lim.word ∧ |(c j:ℤ)*z j*z j|≤lim.word) →
    (∀ j≤targets.length, ((∑ i ∈ Finset.range j, c i : ℕ):ℤ)≤lim.word) →
    Meets lim P entry depth [ta,ca,targets.length,dst] initial (300*targets.length+150)
      (fun r out => Certificate left right targets 1 dst lim.space 0 out r ∧
        SameOutside initial out dst (1+4*targets.length))

def tally (c : ℕ → ℕ) (j : ℕ) := ∑ i ∈ Finset.range j, c i

def pipeline (produce report : ℕ) : Stmt :=
  .call produce [v 0,v 1,v 2,v 3,v 4] 5 ;;
  .call report [v 4 +' k 1 +' k 4 *' v 1,
    v 4 +' k 1 +' k 5 *' v 1, v 5, v 4] 0

def occupancy (left right targets : List ℤ) (zbase cbase : ℕ) (out : ℕ → ℤ) : Prop :=
  ∀ i : Fin targets.length, out (zbase+i.val)=targets.get i ∧
    (out (cbase+i.val)=0 ∨ out (cbase+i.val)=1) ∧
    (out (cbase+i.val)=1 ↔ pairHit left right (targets.get i))

theorem binary_pipeline {P : Program} {entry producer report store depth : ℕ} {lim : Limits}
    (wrap : P[entry]?=some (pipeline producer report))
    {reportStmt : Stmt} (main : P[report]?=some reportStmt) (writer : P[store]?=some (LightArgumentTable.stores 0 4))
    (reportOK : reportWorks store reportStmt)
    (left right targets : List ℤ) (μ : ℕ → ℤ) (src n params fields dst keepEnd U T : ℕ)
    (ht : targets.length≤n) (hz : ∀ i : Fin targets.length, |targets.get i|≤(U:ℤ))
    (hdepth : depth+1<lim.depth) (hword : (lim.space:ℤ)≤lim.word) (h5 : (5:ℤ)≤lim.word)
    (hu : (U:ℤ)≤lim.word) (hu2 : (U:ℤ)*(U:ℤ)≤lim.word)
    (hspace : dst+1+6*n≤lim.space) (hkeep : keepEnd≤dst)
    (build : Meets lim P producer (depth+1) [src,n,params,fields,dst] μ T
      (fun m ν => m=(targets.length:ℤ) ∧ (∀ j<keepEnd, ν j=μ j) ∧
        occupancy left right targets (dst+1+4*n) (dst+1+5*n) ν)) :
    Meets lim P entry depth [src,n,params,fields,dst] μ (T+300*n+300)
      (fun r out => Certificate left right targets 1 dst lim.space 0 out r ∧
        ∀ j<keepEnd, out j=μ j) := by
  apply Meets.of_body wrap
  unfold pipeline
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen build ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro m ν ⟨rfl,initialKeep,occ⟩; try with_unfolding_none refine Ends.skip ?_)
  let z (j : ℕ) := ν (dst+1+4*n+j)
  let c (j : ℕ) := (ν (dst+1+5*n+j)).toNat
  have labels (i : Fin targets.length) : z i=targets.get i := (occ i).1
  have readC (j : ℕ) (hj : j<targets.length) :
      ν (dst+1+5*n+j)=(c j:ℤ) := by
    rcases (occ ⟨j,hj⟩).2.1 with h|h <;> change ν (dst+1+5*n+j)=_ at h <;> simp [c,h]
  have binary (j : ℕ) (hj : j<targets.length) : c j=0 ∨ c j=1 := by
    rcases (occ ⟨j,hj⟩).2.1 with h|h <;> change ν (dst+1+5*n+j)=_ at h <;> simp [c,h]
  have valid (i : Fin targets.length) : 0<c i ↔ pairHit left right (targets.get i) := by
    rw [← (occ i).2.2,readC i i.isLt]
    rcases binary i i.isLt with h|h <;> simp [h]
  have hz' (j : ℕ) (hj : j<targets.length) : |z j|≤lim.word :=
    (show |z j|≤(U:ℤ) by rw [show z j=targets.get ⟨j,hj⟩ from labels ⟨j,hj⟩]; exact hz _).trans hu
  have moments (j : ℕ) (hj : j<targets.length) :
      |(c j:ℤ)*z j|≤lim.word ∧ |(c j:ℤ)*z j*z j|≤lim.word := by
    have bound : |z j|≤(U:ℤ) := by
      rw [show z j=targets.get ⟨j,hj⟩ from labels ⟨j,hj⟩]
      exact hz _
    rcases binary j hj with h|h
    · simp [h]; omega
    · simpa [h,abs_mul] using And.intro (bound.trans hu)
        ((mul_le_mul bound bound (abs_nonneg _) (by positivity)).trans hu2)
  have hs (j : ℕ) (hj : j≤targets.length) : (tally c j:ℤ)≤lim.word := by
    have small : tally c j≤j := calc
      _ ≤ ∑ _i ∈ Finset.range j, 1 := Finset.sum_le_sum (fun k hk => by
        have := binary k (lt_of_lt_of_le (Finset.mem_range.mp hk) hj); omega)
      _ = j := by simp
    omega
  have assembled := reportOK (ta:=dst+1+4*n) (ca:=dst+1+5*n) (dst:=dst)
    (depth:=depth+1) main writer left right targets ν z c labels valid hword hdepth (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega)
    (fun _ _ => rfl) readC hz' (fun j hj => by have := binary j hj; omega) moments hs
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen assembled ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro r out ⟨ok,afterKeep⟩; try with_unfolding_none refine Ends.skip ?_)
  refine ⟨ok,?_⟩
  intro j hj
  exact (afterKeep _ (Or.inl (by omega))).trans (initialKeep _ hj)

end ThreeSumFuture.OccupancyAssembly



open Light ThreeSum StageBounds Filter
open ThreeSum.LightWeightedGlobalFastProgramProof (Receipt scanFree)


/-- Closure of the small-slack power bound under addition. The underlying
estimate is Wang's `Submission.ThreeSum.StageBounds.PowerBound.add_same`. -/
private theorem occupancyBudgetAdd {f g : ℕ → ℕ} {a : ℝ}
    (hf : PowerBound f a) (hg : PowerBound g a) :
    PowerBound (fun n => f n+g n) a := by
  intro d hd
  filter_upwards [hf (d/2) (by linarith), hg (d/2) (by linarith),
    (PowerBound.const 2) (d/2) (by linarith), eventually_ge_atTop (1:ℕ)] with n hfn hgn htwo hn
  have hnR : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  simp only [zero_add,Nat.cast_ofNat] at htwo
  rw [Nat.cast_add]
  calc
    _ ≤ 2*(n:ℝ)^(a+d/2) := by linarith
    _ ≤ (n:ℝ)^(d/2)*(n:ℝ)^(a+d/2) :=
      mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hnR.le _)
    _ = (n:ℝ)^(a+d) := by rw [← Real.rpow_add hnR]; congr 1; ring

private theorem restrictedOccupancy (κ : ℕ) (hκ : κ ≤ 1) (r : ℝ) (hr : 8/5 < r) :
    ∀ (wrapper report : Stmt),
      ∃ (m b p K cutoff : ℕ) (P : Program) (need : ℕ → ℕ → Need) (time : ℕ → ℕ) (a : ℝ),
        0<m ∧ 1<WeightedGlobalCoverScale.outputSize m ∧ 1<b ∧ p.Prime ∧ PolyNeed need ∧
        1≤a ∧ a<r ∧ PowerBound time a ∧
        (∀ n U, 5+(U+1)^2≤(need n U).word ∧ 1+6*n≤(need n U).cells ∧ 2≤(need n U).depth) ∧
        P[0]?=some wrapper ∧ P[1]?=some report ∧ P[2]?=some (LightArgumentTable.stores 0 4) ∧
        let M := WeightedGlobalCoverScale.outputSize m
        ∀ [Fact p.Prime] {lim : Limits} {n src free : ℕ} (x : Fin n → ℤ) (mem : ℕ → ℤ),
          cutoff≤n → 0<n → src+n≤free → Seg mem src (List.ofFn x) →
          (∀ i, |x i|≤((n^κ : ℕ):ℤ)) →
          ∀ c<p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ)),
          ∀ initialized, Receipt M b p K κ n free c mem initialized →
          ∀ (i : ℕ) (hi : i<ColorParameters.count (LightColorParametersCosts.width n))
            (input : ℕ → ℤ),
          let fields := scanFree M b p K κ n free
          let dst := fields+6
          let par := ColorParameters.parameter hi
          let xs := ColorClassLists.classList par x 0 1
          let ys := ColorClassLists.classList par x 1 1
          let zs := ColorClassLists.classList par x 2 (-1)
          Kept initialized input fields → Seg input fields (ColorParameters.fields par) →
          ∀ depth, (need n (n^κ)).Ok lim dst depth →
          Meets lim P 3 (depth+1)
            [src,n,LightWeightedGlobalGlobalPrelude.params free,fields,dst] input (time n)
            (fun len out => len=(zs.length:ℤ) ∧ Kept input out fields ∧
              ∀ j : Fin zs.length, out (dst+1+4*n+j.val)=zs.get j ∧
                (out (dst+1+5*n+j.val)=0 ∨ out (dst+1+5*n+j.val)=1) ∧
                (out (dst+1+5*n+j.val)=1 ↔
                  ThreeSumFuture.GroupedMomentReport.pairHit xs ys (zs.get j))) := by
  intro wrapper report
  obtain ⟨P,need,T,poly,timeBound,enough,slot0,slot1,slot2,dense⟩ :=
    ThreeSumFuture.light_colored_dense_occupancy wrapper report
  have scale : 1 < WeightedGlobalCoverScale.outputSize 1 := by
    have h := WeightedGlobalCoverScale.outputSize_ge_sixteen (m:=1) (by decide)
    omega
  refine ⟨1,2,2,1,1,P,need,T,8/5,by decide,scale,by decide,Nat.prime_two,
    poly,by norm_num,hr,timeBound,enough,slot0,slot1,slot2,?_⟩
  dsimp only
  intro inst lim n src free x mem _ hn hsrc original mag c _ initialized receipt i hi input kept fields depth room
  let M := WeightedGlobalCoverScale.outputSize 1
  let f := scanFree M 2 2 1 κ n free
  let params := LightWeightedGlobalGlobalPrelude.params free
  obtain ⟨_,_,scales,_,initialKeep⟩ := receipt
  have gap : free+33 ≤ f := by
    unfold f scanFree LightWeightedGlobalGlobalPrelude.finish LightWeightedGlobalGlobalPrelude.backend
    omega
  have hp : params < f := by unfold params LightWeightedGlobalGlobalPrelude.params; omega
  have bits₀ : initialized params = (n.log2:ℤ) := by
    have h := scales 0 (by simp [LightScales.values])
    simpa only [params,LightScales.values,Scales.inputBits,Nat.add_zero,List.getElem_cons_zero] using h
  have bits : input params = (n.log2:ℤ) := (kept _ hp).trans bits₀
  have read : Seg input src (List.ofFn x) := by
    intro j hj
    have jn : j<n := by simpa using hj
    exact (kept (src+j) (by change src+j<f; omega)).trans
      ((initialKeep (src+j) (by omega)).trans (original j hj))
  have bound (j : Fin n) : |x j| ≤ (n:ℤ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hκ with e|e
    · have one : |x j| ≤ 1 := by simpa [e] using mag j
      exact one.trans (by exact_mod_cast (show 1≤n by omega))
    · simpa [e] using mag j
  exact dense x (ColorParameters.parameter hi) input src params f (f+6) depth (n^κ)
    read bits fields bound (by omega) hp rfl room

private theorem restrictedBuffered (κ : ℕ) (hκ : κ ≤ 1) (r : ℝ) (hr : 8/5 < r) :
    ∃ (m b p K cutoff entry cap : ℕ) (color : Program)
        (colorNeed : ℕ → ℕ → Need) (colorTime exceptionCount : ℕ → ℕ) (a : ℝ),
        0 < m ∧ 1 < WeightedGlobalCoverScale.outputSize m ∧
        1 < b ∧ p.Prime ∧ PolyNeed colorNeed ∧
        0 ≤ a ∧ a < r ∧ PowerBound colorTime a ∧
        PowerBound exceptionCount ((0.92026 : ℚ) : ℝ) ∧
        let M := WeightedGlobalCoverScale.outputSize m
        ∀ [Fact p.Prime] {lim : Limits} {n src free : ℕ} (x : Fin n → ℤ) (mem : ℕ → ℤ),
          cutoff ≤ n → 0 < n → src + n ≤ free →
          Seg mem src (List.ofFn x) → (∀ i, |x i| ≤ ((n ^ κ : ℕ) : ℤ)) →
          ∀ c < p ^ (LightWeightedGlobalDimensions.dim M b p K n (n ^ κ)),
          ∀ initialized, Receipt M b p K κ n free c mem initialized →
          ∀ (i : ℕ) (hi : i < ColorParameters.count (LightColorParametersCosts.width n))
            (input : ℕ → ℤ),
          Kept initialized input (scanFree M b p K κ n free) →
          Seg input (scanFree M b p K κ n free)
            (ColorParameters.fields (ColorParameters.parameter hi)) →
          ∀ depth, (colorNeed n (n ^ κ)).Ok lim (scanFree M b p K κ n free + 6) depth →
          Meets lim color entry depth
            [src, n, LightWeightedGlobalGlobalPrelude.params free, scanFree M b p K κ n free,
              scanFree M b p K κ n free + 6] input (colorTime n)
            (fun verdict out =>
              ThreeSumFuture.GroupedMomentReport.Certificate
                (ColorClassLists.classList (ColorParameters.parameter hi) x 0 1)
                (ColorClassLists.classList (ColorParameters.parameter hi) x 1 1)
                (ColorClassLists.classList (ColorParameters.parameter hi) x 2 (-1))
                cap (scanFree M b p K κ n free + 6) lim.space (exceptionCount n) out verdict ∧
              Kept input out (scanFree M b p K κ n free)) := by
  obtain ⟨report,works⟩ := ThreeSumFuture.light_physical_singleton_report 2
  let wrap := ThreeSumFuture.OccupancyAssembly.pipeline 3 1
  obtain ⟨m,b,p,K,cutoff,P,need,T,a,hm,hM,hb,hp,hneed,ha,hmargin,hT,
    enough,hw,hr,hs,hbuild⟩ :=
    restrictedOccupancy κ hκ r hr wrap report
  have hid : PowerBound (fun n : ℕ => n) 1 := by
    intro d hd
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    calc
      (n:ℝ) = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (n:ℝ)^(1+d) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have linear : PowerBound (fun n : ℕ => 300*n) 1 := by
    simpa using (PowerBound.const 300).mul hid
  have timeBound : PowerBound (fun n => T n+300*n+300) a :=
    occupancyBudgetAdd (occupancyBudgetAdd hT (linear.mono_exponent ha))
      ((PowerBound.const 300).mono_exponent (by linarith))
  refine ⟨m,b,p,K,cutoff,0,1,P,need,(fun n => T n+300*n+300),(fun _ => 0),a,
    hm,hM,hb,hp,hneed,by linarith,hmargin,timeBound,
    (PowerBound.const 0).mono_exponent (by norm_num),?_⟩
  dsimp only
  intro inst lim n src free x mem hcut hn hsrc hseg hx c hc initial hrec i hi input hkeep hparams depth hok
  let M := WeightedGlobalCoverScale.outputSize m
  let fields := scanFree M b p K κ n free
  let cp := ColorParameters.parameter hi
  let X := ColorClassLists.classList cp x 0 1
  let Y := ColorClassLists.classList cp x 1 1
  let Z := ColorClassLists.classList cp x 2 (-1)
  have targetsFit : Z.length≤n := ColorClassLists.length_classList_le cp x 2 (-1)
  have bounded (j : Fin Z.length) : |Z.get j|≤((n^κ:ℕ):ℤ) := by
    have hmem : Z.get j ∈ ColorClassLists.classList cp x 2 (-1) := List.get_mem Z j
    obtain ⟨k,_,hk⟩ := (Coloring.mem_negValues x (ColorClassLists.indexColor cp) (Z.get j)).mp
      ((ColorClassLists.mem_negClassList cp x (Z.get j)).mp hmem)
    rw [← hk,abs_neg]
    exact hx k
  obtain ⟨floorW,floorC,floorD⟩ := enough n (n^κ)
  let U := n^κ
  have w5 : 5≤(need n U).word := le_trans (by omega : 5≤5+(U+1)^2) floorW
  have wU : U≤(need n U).word := le_trans (by nlinarith : U≤5+(U+1)^2) floorW
  have wU2 : U*U≤(need n U).word := le_trans (by nlinarith : U*U≤5+(U+1)^2) floorW
  have h5 : (5:ℤ)≤lim.word := (Int.ofNat_le.mpr w5).trans hok.word
  have hU : (U:ℤ)≤lim.word := (Int.ofNat_le.mpr wU).trans hok.word
  have hU2 : (U:ℤ)*(U:ℤ)≤lim.word := by
    simpa only [Nat.cast_mul] using (Int.ofNat_le.mpr wU2).trans hok.word
  have cells : fields+6+1+6*n≤lim.space := by
    have full : fields+6+(need n (n^κ)).cells≤lim.space := hok.cells
    omega
  have dep : depth+1<lim.depth := by have := hok.depth; omega
  have supply := hbuild x mem hcut hn hsrc hseg hx c hc initial hrec i hi input hkeep hparams depth hok
  exact ThreeSumFuture.OccupancyAssembly.binary_pipeline
    (entry:=0) (producer:=3) (report:=1) (store:=2) hw hr hs works
    X Y Z input src n (LightWeightedGlobalGlobalPrelude.params free) fields (fields+6) fields (n^κ) (T n)
    targetsFit bounded dep hok.space h5 hU hU2 cells (by omega) supply

private theorem restrictedKernel (κ : ℕ) (hκ : κ ≤ 1) (r : ℝ) (hr : 8/5 < r) :
    ∃ (m b p K cutoff entry : ℕ) (color : Program)
        (colorNeed : ℕ → ℕ → Need) (colorTime : ℕ → ℕ) (a : ℝ),
        0 < m ∧ 1 < WeightedGlobalCoverScale.outputSize m ∧
        1 < b ∧ p.Prime ∧ PolyNeed colorNeed ∧
        0 ≤ a ∧ a < r ∧ PowerBound colorTime a ∧
        let M := WeightedGlobalCoverScale.outputSize m
        ∀ [Fact p.Prime] {lim : Limits} {n src free : ℕ} (x : Fin n → ℤ) (mem : ℕ → ℤ),
          cutoff ≤ n → 0 < n → src + n ≤ free →
          Seg mem src (List.ofFn x) → (∀ i, |x i| ≤ ((n ^ κ : ℕ) : ℤ)) →
          ∀ c < p ^ (LightWeightedGlobalDimensions.dim M b p K n (n ^ κ)),
          ∀ initialized, Receipt M b p K κ n free c mem initialized →
          ∀ (i : ℕ) (hi : i < ColorParameters.count (LightColorParametersCosts.width n))
            (input : ℕ → ℤ),
          Kept initialized input (scanFree M b p K κ n free) →
          Seg input (scanFree M b p K κ n free)
            (ColorParameters.fields (ColorParameters.parameter hi)) →
          ∀ depth, (colorNeed n (n ^ κ)).Ok lim (scanFree M b p K κ n free + 6) depth →
          Meets lim color entry depth
            [src, n, LightWeightedGlobalGlobalPrelude.params free, scanFree M b p K κ n free,
              scanFree M b p K κ n free + 6] input (colorTime n)
            (fun verdict out =>
              (verdict = 0 ∨ verdict = 1) ∧
              (verdict = 1 ↔ ColorClassLists.witness (ColorParameters.parameter hi) x) ∧
              Kept input out (scanFree M b p K κ n free)) := by
  obtain ⟨m,b,p,K,cutoff,entry,cap,color,need,time,exceptions,a,hm,hM,hb,hp,hneed,ha,hmargin,htime,_,h⟩ :=
    restrictedBuffered κ hκ r hr
  refine ⟨m,b,p,K,cutoff,entry,color,need,time,a,hm,hM,hb,hp,hneed,ha,hmargin,htime,?_⟩
  dsimp only
  intro inst lim n src free x mem hcut hn hs hseg hx c hc initial hrec i hi input hkeep hfields depth hok
  have run := h x mem hcut hn hs hseg hx c hc initial hrec i hi input hkeep hfields depth hok
  apply Light.Meets.mono run le_rfl
  intro bit out result
  obtain ⟨cert,keep⟩ := result
  obtain ⟨isBit,verdict⟩ := ThreeSumFuture.buffered_moment_report_sound _ _ _ _ _ _ _ out bit cert
  refine ⟨isBit,verdict.trans ?_,keep⟩
  constructor
  · rintro ⟨z,hz,u,hu,v,hv,he⟩
    exact ⟨u,hu,v,hv,z,hz,he⟩
  · rintro ⟨u,hu,v,hv,z,hz,he⟩
    exact ⟨z,hz,u,hu,v,hv,he⟩

theorem solution (κ : ℕ) (hκ : κ ≤ 1) (r : ℝ) (hr : 8/5 < r) :
    ThreeSumApsp.WordRam.SolvedInTimeAt EndStatement.ThreeSum κ r 0 := by
  obtain ⟨m, b, p, K, cutoff, entry, color, colorNeed, colorTime, a,
    hm, hM, hb, hp, hneed, ha, hmargin, htime, hcolor⟩ :=
    restrictedKernel κ hκ r hr
  letI : Fact p.Prime := ⟨hp⟩
  let M := WeightedGlobalCoverScale.outputSize m
  let P := LightWeightedGlobalFastProgram.program M b p K κ color entry
  let main := LightWeightedGlobalFastProgram.mainEntry color
  let T := fun n => LightWeightedGlobalFastProgramProof.time M b p K κ (colorTime n) n
  let need := WeightedGlobalFastProgramResources.need M b p K κ colorNeed
  have hfast : TernarySolverEndBridge.FastExecution P main κ cutoff T need := by
    intro lim src n free depth x mem hcut hn hsrc hlimits hmem hx
    exact WeightedGlobalFastProgramResources.meets_of_color color colorNeed x mem hM hb hn
      (by omega) hlimits (hcolor x mem hcut hn hsrc hmem hx)
  have hpoly : PolyNeed need :=
    WeightedGlobalFastProgramResources.polyNeed hM hb κ hneed
  have hT : PowerBound T a :=
    WeightedGlobalFastProgramBudget.full hm hb htime ha
  exact TernaryEndBridge.solvedAt_of_solves (TernarySolverEndBridge.hybrid_solves hfast)
    (TernarySolverEndBridge.hybrid_polyNeed hpoly κ cutoff)
    (TernaryHybridCosts.timeUpTo_eventually hT ha hmargin κ cutoff)
