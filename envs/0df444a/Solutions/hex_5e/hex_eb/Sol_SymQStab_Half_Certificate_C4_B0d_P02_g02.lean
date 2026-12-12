-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:42:36.877785+00:00
-- url     : https://prove2.me/submissions/ae975f93-d0c3-4e0f-a6a4-21ea58efa24a

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0d_sub_47_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36430050 36430050) (.lf 39698161 42106145)) (.spT (.lf 36282431 36282431) (.lf 39582028 41970656))) (.spC (.spT (.lf 36140121 36140121) (.lf 39446907 41816236)) (.spT (.lf 36002875 36002875) (.lf 39331509 41681605)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_47_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35870467 35870467) (.lf 39216566 41547485)) (.spT (.lf 35742682 35742682) (.lf 39101897 41413705))) (.spC (.spT (.lf 35619317 35619317) (.lf 38987415 41318260)) (.spT (.lf 35500183 35500183) (.lf 38892324 41185132)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_47_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35385098 35385098) (.lf 38779630 41072898)) (.spT (.lf 35273894 35273894) (.lf 38685091 40940545))) (.spC (.spT (.lf 35166409 35166409) (.lf 38590774 40846264)) (.spT (.lf 35062491 35062491) (.lf 38496604 40752095)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_47_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34961996 34961996) (.lf 38421707 40658400)) (.spT (.lf 34864788 34864788) (.lf 38346738 40545946))) (.spC (.spT (.lf 34770737 34770737) (.lf 38253245 40471196)) (.spT (.lf 34679721 34679721) (.lf 38178569 40377850)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_47_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34591623 34591623) (.lf 38106799 40287320)) (.spT (.lf 34506333 34506333) (.lf 38032444 40212965))) (.spC (.spT (.lf 34423744 34423744) (.lf 37958235 40120203)) (.spT (.lf 34343758 34343758) (.lf 37884170 40046138)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_47_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34266278 34266278) (.lf 37810303 39972208)) (.spT (.lf 34191214 34191214) (.lf 37754971 39898432))) (.spC (.spT (.lf 34118479 34118479) (.lf 37699683 39824737)) (.spT (.lf 34047991 34047991) (.lf 37644486 39769539)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_47_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33979672 33979672) (.lf 37589957 39696664)) (.spT (.lf 33913445 33913445) (.lf 37534947 39641654))) (.spC (.spT (.lf 33849239 33849239) (.lf 37480027 39568424)) (.spT (.lf 33786985 33786985) (.lf 37425151 39513548)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_47_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33726619 33726619) (.lf 37370293 39458583)) (.spT (.lf 33668077 33668077) (.lf 37333816 39403869))) (.spC (.spT (.lf 33611300 33611300) (.lf 37279173 39349225)) (.spT (.lf 33556229 33556229) (.lf 37242767 39294617)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_47 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36430050 36430050) (.lf 39698161 42106145)) (.spT (.lf 36282431 36282431) (.lf 39582028 41970656))) (.spC (.spT (.lf 36140121 36140121) (.lf 39446907 41816236)) (.spT (.lf 36002875 36002875) (.lf 39331509 41681605)))) (.spC (.spC (.spT (.lf 35870467 35870467) (.lf 39216566 41547485)) (.spT (.lf 35742682 35742682) (.lf 39101897 41413705))) (.spC (.spT (.lf 35619317 35619317) (.lf 38987415 41318260)) (.spT (.lf 35500183 35500183) (.lf 38892324 41185132))))) (.spC (.spC (.spC (.spT (.lf 35385098 35385098) (.lf 38779630 41072898)) (.spT (.lf 35273894 35273894) (.lf 38685091 40940545))) (.spC (.spT (.lf 35166409 35166409) (.lf 38590774 40846264)) (.spT (.lf 35062491 35062491) (.lf 38496604 40752095)))) (.spC (.spC (.spT (.lf 34961996 34961996) (.lf 38421707 40658400)) (.spT (.lf 34864788 34864788) (.lf 38346738 40545946))) (.spC (.spT (.lf 34770737 34770737) (.lf 38253245 40471196)) (.spT (.lf 34679721 34679721) (.lf 38178569 40377850)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34591623 34591623) (.lf 38106799 40287320)) (.spT (.lf 34506333 34506333) (.lf 38032444 40212965))) (.spC (.spT (.lf 34423744 34423744) (.lf 37958235 40120203)) (.spT (.lf 34343758 34343758) (.lf 37884170 40046138)))) (.spC (.spC (.spT (.lf 34266278 34266278) (.lf 37810303 39972208)) (.spT (.lf 34191214 34191214) (.lf 37754971 39898432))) (.spC (.spT (.lf 34118479 34118479) (.lf 37699683 39824737)) (.spT (.lf 34047991 34047991) (.lf 37644486 39769539))))) (.spC (.spC (.spC (.spT (.lf 33979672 33979672) (.lf 37589957 39696664)) (.spT (.lf 33913445 33913445) (.lf 37534947 39641654))) (.spC (.spT (.lf 33849239 33849239) (.lf 37480027 39568424)) (.spT (.lf 33786985 33786985) (.lf 37425151 39513548)))) (.spC (.spC (.spT (.lf 33726619 33726619) (.lf 37370293 39458583)) (.spT (.lf 33668077 33668077) (.lf 37333816 39403869))) (.spC (.spT (.lf 33611300 33611300) (.lf 37279173 39349225)) (.spT (.lf 33556229 33556229) (.lf 37242767 39294617))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B0d_sub_47_p0 c4_B0d_sub_47_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B0d_sub_47_p2 c4_B0d_sub_47_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B0d_sub_47_p4 c4_B0d_sub_47_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B0d_sub_47_p6 c4_B0d_sub_47_p7)))

private theorem c4_B0d_sub_48_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33502810 33502810) (.lf 37199494 39253308)) (.spT (.lf 33450990 33450990) (.lf 37163202 39198869))) (.spC (.spT (.lf 33400719 33400719) (.lf 37108799 39144502)) (.spT (.lf 33351948 33351948) (.lf 37072578 39108280)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_48_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33304630 33304630) (.lf 37036392 39053966)) (.spT (.lf 33258722 33258722) (.lf 37000241 39017815))) (.spC (.spT (.lf 33214179 33214179) (.lf 36964143 38981726)) (.spT (.lf 33170962 33170962) (.lf 36946094 38945628)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_48_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33129029 33129029) (.lf 36910049 38909671)) (.spT (.lf 33088344 33088344) (.lf 36874021 38855630))) (.spC (.spT (.lf 33048869 33048869) (.lf 36838047 38819672)) (.spT (.lf 33010570 33010570) (.lf 36820059 38801685)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_48_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32973413 32973413) (.lf 36784146 38765745)) (.spT (.lf 32937364 32937364) (.lf 36766185 38729823))) (.spC (.spT (.lf 32902393 32902393) (.lf 36730289 38693910)) (.spT (.lf 32868469 32868469) (.lf 36712355 38658041)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_48_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32835563 32835563) (.lf 36695151 38640941)) (.spT (.lf 32803646 32803646) (.lf 36659333 38605123))) (.spC (.spT (.lf 32772693 32772693) (.lf 36641459 38587250)) (.spT (.lf 32742676 32742676) (.lf 36623568 38551467)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_48_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32713571 32713571) (.lf 36605685 38533602)) (.spT (.lf 32685352 32685352) (.lf 42418237 42418237))) (.spC (.spT (.lf 32657997 32657997) (.lf 42403825 42403825)) (.spT (.lf 32631483 32631483) (.lf 42390204 42390204)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_48_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32605787 32605787) (.lf 42377355 42377355)) (.spT (.lf 32580889 32580889) (.lf 42365256 42365256))) (.spC (.spT (.lf 32556768 32556768) (.lf 42353887 42353887)) (.spT (.lf 32533404 32533404) (.lf 42343230 42343230)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_48_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32510779 32510779) (.lf 42333265 42333265)) (.spT (.lf 32488872 32488872) (.lf 42323975 42323975))) (.spC (.spT (.lf 32467667 32467667) (.lf 42315342 42315342)) (.spT (.lf 32447146 32447146) (.lf 42307349 42307349)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_48 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33502810 33502810) (.lf 37199494 39253308)) (.spT (.lf 33450990 33450990) (.lf 37163202 39198869))) (.spC (.spT (.lf 33400719 33400719) (.lf 37108799 39144502)) (.spT (.lf 33351948 33351948) (.lf 37072578 39108280)))) (.spC (.spC (.spT (.lf 33304630 33304630) (.lf 37036392 39053966)) (.spT (.lf 33258722 33258722) (.lf 37000241 39017815))) (.spC (.spT (.lf 33214179 33214179) (.lf 36964143 38981726)) (.spT (.lf 33170962 33170962) (.lf 36946094 38945628))))) (.spC (.spC (.spC (.spT (.lf 33129029 33129029) (.lf 36910049 38909671)) (.spT (.lf 33088344 33088344) (.lf 36874021 38855630))) (.spC (.spT (.lf 33048869 33048869) (.lf 36838047 38819672)) (.spT (.lf 33010570 33010570) (.lf 36820059 38801685)))) (.spC (.spC (.spT (.lf 32973413 32973413) (.lf 36784146 38765745)) (.spT (.lf 32937364 32937364) (.lf 36766185 38729823))) (.spC (.spT (.lf 32902393 32902393) (.lf 36730289 38693910)) (.spT (.lf 32868469 32868469) (.lf 36712355 38658041)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32835563 32835563) (.lf 36695151 38640941)) (.spT (.lf 32803646 32803646) (.lf 36659333 38605123))) (.spC (.spT (.lf 32772693 32772693) (.lf 36641459 38587250)) (.spT (.lf 32742676 32742676) (.lf 36623568 38551467)))) (.spC (.spC (.spT (.lf 32713571 32713571) (.lf 36605685 38533602)) (.spT (.lf 32685352 32685352) (.lf 42418237 42418237))) (.spC (.spT (.lf 32657997 32657997) (.lf 42403825 42403825)) (.spT (.lf 32631483 32631483) (.lf 42390204 42390204))))) (.spC (.spC (.spC (.spT (.lf 32605787 32605787) (.lf 42377355 42377355)) (.spT (.lf 32580889 32580889) (.lf 42365256 42365256))) (.spC (.spT (.lf 32556768 32556768) (.lf 42353887 42353887)) (.spT (.lf 32533404 32533404) (.lf 42343230 42343230)))) (.spC (.spC (.spT (.lf 32510779 32510779) (.lf 42333265 42333265)) (.spT (.lf 32488872 32488872) (.lf 42323975 42323975))) (.spC (.spT (.lf 32467667 32467667) (.lf 42315342 42315342)) (.spT (.lf 32447146 32447146) (.lf 42307349 42307349))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B0d_sub_48_p0 c4_B0d_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B0d_sub_48_p2 c4_B0d_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B0d_sub_48_p4 c4_B0d_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B0d_sub_48_p6 c4_B0d_sub_48_p7)))

private theorem c4_B0d_sub_49_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58766034 58766034) (.lf 65543172 69951963)) (.spT (.lf 58564942 58564942) (.lf 65383389 69728266))) (.spC (.spT (.lf 58382616 58382616) (.lf 65223933 69568778)) (.spT (.lf 58217372 58217372) (.lf 65160237 69441388)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58067713 58067713) (.lf 65033404 69314617)) (.spT (.lf 57932309 57932309) (.lf 64938233 69187722))) (.spC (.spT (.lf 57809974 57809974) (.lf 64843186 69060952)) (.spT (.lf 57699642 57699642) (.lf 64811524 68997628)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57600360 57600360) (.lf 64749571 68904460)) (.spT (.lf 57511267 57511267) (.lf 76013535 76013535))) (.spC (.spT (.lf 57431587 57431587) (.lf 75994097 75994097)) (.spT (.lf 57360619 57360619) (.lf 75982747 75982747)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57297725 57297725) (.lf 75978865 75978865)) (.spT (.lf 57242327 57242327) (.lf 75981891 75981891))) (.spC (.spT (.lf 55508511 58748679) (.lf 75991317 75991317)) (.spT (.lf 55508511 58748679) (.lf 76006678 76006678)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 55508472 58717547) (.lf 76027551 76027551)) (.spT (.lf 55508472 58717547) (.lf 76053549 76053549))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 55508458 58685995) (.lf 76084317 76084317)) (.spT (.spC (.lf 55535575 58712742) (.lf 55535575 58712742)) (.lf 76119530 76119530))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 55310122 58707937) (.lf 55310122 58707937)) (.lf 76158889 76158889)) (.spT (.spC (.lf 55310122 58707937) (.lf 55310122 58707937)) (.lf 76202120 76202120))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 55337128 58703128) (.lf 55337128 58703128)) (.lf 76248969 76248969)) (.spT (.spC (.lf 55364148 58477097) (.lf 55364148 58477097)) (.lf 76299202 76299202))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 55391024 58472003) (.lf 55391024 58472003)) (.lf 76352604 76352604)) (.spT (.spC (.lf 55418083 58498692) (.lf 55418083 58498692)) (.lf 76408975 76408975))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 55445143 58525396) (.lf 55445143 58525396)) (.lf 76468130 76468130)) (.spT (.spC (.spT (.lf 52149652 52149652) (.lf 55445117 58601363)) (.spT (.lf 52148926 52148926) (.lf 55445117 58601363))) (.lf 76529898 76529898))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52148923 52148923) (.lf 55445117 58601013)) (.spT (.lf 52149623 52149623) (.lf 55472229 58601013))) (.lf 76594118 76594118)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52151006 52151006) (.lf 55472150 58595700)) (.spT (.lf 52153055 52153055) (.lf 55499289 58622839))) (.lf 76660644 76660644)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p12 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52155751 52155751) (.lf 55499222 58622454)) (.spT (.lf 52159077 52159077) (.lf 55526375 58622454))) (.lf 76729337 76729337)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_49_p13 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52163016 52163016) (.lf 55553447 58621684)) (.spT (.lf 52167551 52167551) (.lf 55553447 58648862))) (.lf 76800069 76800069)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_49 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 58766034 58766034) (.lf 65543172 69951963)) (.spT (.lf 58564942 58564942) (.lf 65383389 69728266))) (.spC (.spT (.lf 58382616 58382616) (.lf 65223933 69568778)) (.spT (.lf 58217372 58217372) (.lf 65160237 69441388)))) (.spC (.spC (.spT (.lf 58067713 58067713) (.lf 65033404 69314617)) (.spT (.lf 57932309 57932309) (.lf 64938233 69187722))) (.spC (.spT (.lf 57809974 57809974) (.lf 64843186 69060952)) (.spT (.lf 57699642 57699642) (.lf 64811524 68997628))))) (.spC (.spC (.spC (.spT (.lf 57600360 57600360) (.lf 64749571 68904460)) (.spT (.lf 57511267 57511267) (.lf 76013535 76013535))) (.spC (.spT (.lf 57431587 57431587) (.lf 75994097 75994097)) (.spT (.lf 57360619 57360619) (.lf 75982747 75982747)))) (.spC (.spC (.spT (.lf 57297725 57297725) (.lf 75978865 75978865)) (.spT (.lf 57242327 57242327) (.lf 75981891 75981891))) (.spC (.spT (.lf 55508511 58748679) (.lf 75991317 75991317)) (.spT (.lf 55508511 58748679) (.lf 76006678 76006678)))))) (.spC (.spC (.spC (.spC (.spT (.lf 55508472 58717547) (.lf 76027551 76027551)) (.spT (.lf 55508472 58717547) (.lf 76053549 76053549))) (.spC (.spT (.lf 55508458 58685995) (.lf 76084317 76084317)) (.spT (.spC (.lf 55535575 58712742) (.lf 55535575 58712742)) (.lf 76119530 76119530)))) (.spC (.spC (.spT (.spC (.lf 55310122 58707937) (.lf 55310122 58707937)) (.lf 76158889 76158889)) (.spT (.spC (.lf 55310122 58707937) (.lf 55310122 58707937)) (.lf 76202120 76202120))) (.spC (.spT (.spC (.lf 55337128 58703128) (.lf 55337128 58703128)) (.lf 76248969 76248969)) (.spT (.spC (.lf 55364148 58477097) (.lf 55364148 58477097)) (.lf 76299202 76299202))))) (.spC (.spC (.spC (.spT (.spC (.lf 55391024 58472003) (.lf 55391024 58472003)) (.lf 76352604 76352604)) (.spT (.spC (.lf 55418083 58498692) (.lf 55418083 58498692)) (.lf 76408975 76408975))) (.spC (.spT (.spC (.lf 55445143 58525396) (.lf 55445143 58525396)) (.lf 76468130 76468130)) (.spT (.spC (.spT (.lf 52149652 52149652) (.lf 55445117 58601363)) (.spT (.lf 52148926 52148926) (.lf 55445117 58601363))) (.lf 76529898 76529898)))) (.spC (.spC (.spT (.spC (.spT (.lf 52148923 52148923) (.lf 55445117 58601013)) (.spT (.lf 52149623 52149623) (.lf 55472229 58601013))) (.lf 76594118 76594118)) (.spT (.spC (.spT (.lf 52151006 52151006) (.lf 55472150 58595700)) (.spT (.lf 52153055 52153055) (.lf 55499289 58622839))) (.lf 76660644 76660644))) (.spC (.spT (.spC (.spT (.lf 52155751 52155751) (.lf 55499222 58622454)) (.spT (.lf 52159077 52159077) (.lf 55526375 58622454))) (.lf 76729337 76729337)) (.spT (.spC (.spT (.lf 52163016 52163016) (.lf 55553447 58621684)) (.spT (.lf 52167551 52167551) (.lf 55553447 58648862))) (.lf 76800069 76800069))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B0d_sub_49_p0 c4_B0d_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B0d_sub_49_p2 c4_B0d_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B0d_sub_49_p4 c4_B0d_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B0d_sub_49_p6 c4_B0d_sub_49_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B0d_sub_49_p8 c4_B0d_sub_49_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) c4_B0d_sub_49_p10 c4_B0d_sub_49_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) c4_B0d_sub_49_p12 c4_B0d_sub_49_p13)))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36430050 36430050) (.lf 39698161 42106145)) (.spT (.lf 36282431 36282431) (.lf 39582028 41970656))) (.spC (.spT (.lf 36140121 36140121) (.lf 39446907 41816236)) (.spT (.lf 36002875 36002875) (.lf 39331509 41681605)))) (.spC (.spC (.spT (.lf 35870467 35870467) (.lf 39216566 41547485)) (.spT (.lf 35742682 35742682) (.lf 39101897 41413705))) (.spC (.spT (.lf 35619317 35619317) (.lf 38987415 41318260)) (.spT (.lf 35500183 35500183) (.lf 38892324 41185132))))) (.spC (.spC (.spC (.spT (.lf 35385098 35385098) (.lf 38779630 41072898)) (.spT (.lf 35273894 35273894) (.lf 38685091 40940545))) (.spC (.spT (.lf 35166409 35166409) (.lf 38590774 40846264)) (.spT (.lf 35062491 35062491) (.lf 38496604 40752095)))) (.spC (.spC (.spT (.lf 34961996 34961996) (.lf 38421707 40658400)) (.spT (.lf 34864788 34864788) (.lf 38346738 40545946))) (.spC (.spT (.lf 34770737 34770737) (.lf 38253245 40471196)) (.spT (.lf 34679721 34679721) (.lf 38178569 40377850)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34591623 34591623) (.lf 38106799 40287320)) (.spT (.lf 34506333 34506333) (.lf 38032444 40212965))) (.spC (.spT (.lf 34423744 34423744) (.lf 37958235 40120203)) (.spT (.lf 34343758 34343758) (.lf 37884170 40046138)))) (.spC (.spC (.spT (.lf 34266278 34266278) (.lf 37810303 39972208)) (.spT (.lf 34191214 34191214) (.lf 37754971 39898432))) (.spC (.spT (.lf 34118479 34118479) (.lf 37699683 39824737)) (.spT (.lf 34047991 34047991) (.lf 37644486 39769539))))) (.spC (.spC (.spC (.spT (.lf 33979672 33979672) (.lf 37589957 39696664)) (.spT (.lf 33913445 33913445) (.lf 37534947 39641654))) (.spC (.spT (.lf 33849239 33849239) (.lf 37480027 39568424)) (.spT (.lf 33786985 33786985) (.lf 37425151 39513548)))) (.spC (.spC (.spT (.lf 33726619 33726619) (.lf 37370293 39458583)) (.spT (.lf 33668077 33668077) (.lf 37333816 39403869))) (.spC (.spT (.lf 33611300 33611300) (.lf 37279173 39349225)) (.spT (.lf 33556229 33556229) (.lf 37242767 39294617))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33502810 33502810) (.lf 37199494 39253308)) (.spT (.lf 33450990 33450990) (.lf 37163202 39198869))) (.spC (.spT (.lf 33400719 33400719) (.lf 37108799 39144502)) (.spT (.lf 33351948 33351948) (.lf 37072578 39108280)))) (.spC (.spC (.spT (.lf 33304630 33304630) (.lf 37036392 39053966)) (.spT (.lf 33258722 33258722) (.lf 37000241 39017815))) (.spC (.spT (.lf 33214179 33214179) (.lf 36964143 38981726)) (.spT (.lf 33170962 33170962) (.lf 36946094 38945628))))) (.spC (.spC (.spC (.spT (.lf 33129029 33129029) (.lf 36910049 38909671)) (.spT (.lf 33088344 33088344) (.lf 36874021 38855630))) (.spC (.spT (.lf 33048869 33048869) (.lf 36838047 38819672)) (.spT (.lf 33010570 33010570) (.lf 36820059 38801685)))) (.spC (.spC (.spT (.lf 32973413 32973413) (.lf 36784146 38765745)) (.spT (.lf 32937364 32937364) (.lf 36766185 38729823))) (.spC (.spT (.lf 32902393 32902393) (.lf 36730289 38693910)) (.spT (.lf 32868469 32868469) (.lf 36712355 38658041)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32835563 32835563) (.lf 36695151 38640941)) (.spT (.lf 32803646 32803646) (.lf 36659333 38605123))) (.spC (.spT (.lf 32772693 32772693) (.lf 36641459 38587250)) (.spT (.lf 32742676 32742676) (.lf 36623568 38551467)))) (.spC (.spC (.spT (.lf 32713571 32713571) (.lf 36605685 38533602)) (.spT (.lf 32685352 32685352) (.lf 42418237 42418237))) (.spC (.spT (.lf 32657997 32657997) (.lf 42403825 42403825)) (.spT (.lf 32631483 32631483) (.lf 42390204 42390204))))) (.spC (.spC (.spC (.spT (.lf 32605787 32605787) (.lf 42377355 42377355)) (.spT (.lf 32580889 32580889) (.lf 42365256 42365256))) (.spC (.spT (.lf 32556768 32556768) (.lf 42353887 42353887)) (.spT (.lf 32533404 32533404) (.lf 42343230 42343230)))) (.spC (.spC (.spT (.lf 32510779 32510779) (.lf 42333265 42333265)) (.spT (.lf 32488872 32488872) (.lf 42323975 42323975))) (.spC (.spT (.lf 32467667 32467667) (.lf 42315342 42315342)) (.spT (.lf 32447146 32447146) (.lf 42307349 42307349))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 58766034 58766034) (.lf 65543172 69951963)) (.spT (.lf 58564942 58564942) (.lf 65383389 69728266))) (.spC (.spT (.lf 58382616 58382616) (.lf 65223933 69568778)) (.spT (.lf 58217372 58217372) (.lf 65160237 69441388)))) (.spC (.spC (.spT (.lf 58067713 58067713) (.lf 65033404 69314617)) (.spT (.lf 57932309 57932309) (.lf 64938233 69187722))) (.spC (.spT (.lf 57809974 57809974) (.lf 64843186 69060952)) (.spT (.lf 57699642 57699642) (.lf 64811524 68997628))))) (.spC (.spC (.spC (.spT (.lf 57600360 57600360) (.lf 64749571 68904460)) (.spT (.lf 57511267 57511267) (.lf 76013535 76013535))) (.spC (.spT (.lf 57431587 57431587) (.lf 75994097 75994097)) (.spT (.lf 57360619 57360619) (.lf 75982747 75982747)))) (.spC (.spC (.spT (.lf 57297725 57297725) (.lf 75978865 75978865)) (.spT (.lf 57242327 57242327) (.lf 75981891 75981891))) (.spC (.spT (.lf 55508511 58748679) (.lf 75991317 75991317)) (.spT (.lf 55508511 58748679) (.lf 76006678 76006678)))))) (.spC (.spC (.spC (.spC (.spT (.lf 55508472 58717547) (.lf 76027551 76027551)) (.spT (.lf 55508472 58717547) (.lf 76053549 76053549))) (.spC (.spT (.lf 55508458 58685995) (.lf 76084317 76084317)) (.spT (.spC (.lf 55535575 58712742) (.lf 55535575 58712742)) (.lf 76119530 76119530)))) (.spC (.spC (.spT (.spC (.lf 55310122 58707937) (.lf 55310122 58707937)) (.lf 76158889 76158889)) (.spT (.spC (.lf 55310122 58707937) (.lf 55310122 58707937)) (.lf 76202120 76202120))) (.spC (.spT (.spC (.lf 55337128 58703128) (.lf 55337128 58703128)) (.lf 76248969 76248969)) (.spT (.spC (.lf 55364148 58477097) (.lf 55364148 58477097)) (.lf 76299202 76299202))))) (.spC (.spC (.spC (.spT (.spC (.lf 55391024 58472003) (.lf 55391024 58472003)) (.lf 76352604 76352604)) (.spT (.spC (.lf 55418083 58498692) (.lf 55418083 58498692)) (.lf 76408975 76408975))) (.spC (.spT (.spC (.lf 55445143 58525396) (.lf 55445143 58525396)) (.lf 76468130 76468130)) (.spT (.spC (.spT (.lf 52149652 52149652) (.lf 55445117 58601363)) (.spT (.lf 52148926 52148926) (.lf 55445117 58601363))) (.lf 76529898 76529898)))) (.spC (.spC (.spT (.spC (.spT (.lf 52148923 52148923) (.lf 55445117 58601013)) (.spT (.lf 52149623 52149623) (.lf 55472229 58601013))) (.lf 76594118 76594118)) (.spT (.spC (.spT (.lf 52151006 52151006) (.lf 55472150 58595700)) (.spT (.lf 52153055 52153055) (.lf 55499289 58622839))) (.lf 76660644 76660644))) (.spC (.spT (.spC (.spT (.lf 52155751 52155751) (.lf 55499222 58622454)) (.spT (.lf 52159077 52159077) (.lf 55526375 58622454))) (.lf 76729337 76729337)) (.spT (.spC (.spT (.lf 52163016 52163016) (.lf 55553447 58621684)) (.spT (.lf 52167551 52167551) (.lf 55553447 58648862))) (.lf 76800069 76800069))))))) = true) :=
  ⟨c4_B0d_sub_47, c4_B0d_sub_48, c4_B0d_sub_49⟩
