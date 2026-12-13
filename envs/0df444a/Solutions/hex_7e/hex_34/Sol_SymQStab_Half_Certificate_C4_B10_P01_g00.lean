-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:13.424932+00:00
-- url     : https://prove2.me/submissions/89c22bd9-2ee4-4bca-a39f-d66e658e0a2f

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

private theorem c4_B10_sub_37_p0 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9947308 17601983) (.lf 12011843 21261842)) (.spT (.lf 9927955 17550680) (.lf 11988474 21203418))) (.lf 16121404 28555168)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p1 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9903771 17503151) (.lf 11959271 21146991)) (.spT (.lf 9884447 17405298) (.lf 11935936 21088653))) (.lf 16097823 28452985)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p2 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9825086 17344531) (.lf 11920483 21023118)) (.spT (.lf 9805707 17304763) (.lf 11896971 20976094))) (.lf 16050723 28343125)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p3 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9780328 17245791) (.lf 11866180 20907620)) (.spT (.lf 9761189 17200708) (.lf 11842959 20855371))) (.lf 16019404 28233510)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p4 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9743550 17106260) (.lf 11821558 20800497)) (.spT (.lf 9724648 17056096) (.lf 11798626 20743166))) (.lf 15988147 28124169)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p5 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9705674 17006990) (.lf 11775604 20686867)) (.spT (.lf 9650288 16964792) (.lf 11764160 20641092))) (.lf 15956950 28030580)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p6 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9626773 16917604) (.lf 11735495 20584946)) (.spT (.lf 9612720 16865851) (.lf 11718363 20527839))) (.lf 15925815 27937173)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p7 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9593963 16779815) (.lf 11695498 20480344)) (.spT (.lf 9579937 16733929) (.lf 11678399 20429048))) (.lf 15894740 27828411)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p8 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9561679 16686768) (.lf 11656142 20374845)) (.spT (.lf 9547680 16640970) (.lf 11639076 20323646))) (.lf 15864447 27737351)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p9 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9479034 16553044) (.lf 11610682 20272091)) (.spT (.lf 9515069 16511240) (.lf 11599322 20226648))) (.lf 15841231 27652225)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p10 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9496516 16463024) (.lf 11576705 20171187)) (.spT (.lf 9477914 16424933) (.lf 11554028 20125833))) (.lf 15810344 27559609)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p11 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9418970 16379002) (.lf 11537112 20074484)) (.spT (.lf 9400483 16340968) (.lf 11514468 20029196))) (.lf 15787195 27474731)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p12 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9346369 16255382) (.lf 11503223 19984943)) (.spT (.lf 9328007 16217510) (.lf 11480624 19939744))) (.lf 15756286 27382002)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p13 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9318897 16174056) (.lf 11469412 19892654)) (.spT (.lf 9300553 16124932) (.lf 11446834 19836210))) (.lf 15740899 27305067)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p14 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9282406 16099642) (.lf 11424499 19803679)) (.spT (.lf 9264097 16039611) (.lf 11401966 19758612))) (.lf 15710185 27212895)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_37_p15 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9242024 15977662) (.lf 11402207 19719011)) (.spT (.lf 9223795 15940062) (.lf 11379718 19674032))) (.lf 15679531 27136260)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_37 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9947308 17601983) (.lf 12011843 21261842)) (.spT (.lf 9927955 17550680) (.lf 11988474 21203418))) (.lf 16121404 28555168)) (.spT (.spC (.spT (.lf 9903771 17503151) (.lf 11959271 21146991)) (.spT (.lf 9884447 17405298) (.lf 11935936 21088653))) (.lf 16097823 28452985))) (.spC (.spT (.spC (.spT (.lf 9825086 17344531) (.lf 11920483 21023118)) (.spT (.lf 9805707 17304763) (.lf 11896971 20976094))) (.lf 16050723 28343125)) (.spT (.spC (.spT (.lf 9780328 17245791) (.lf 11866180 20907620)) (.spT (.lf 9761189 17200708) (.lf 11842959 20855371))) (.lf 16019404 28233510)))) (.spC (.spC (.spT (.spC (.spT (.lf 9743550 17106260) (.lf 11821558 20800497)) (.spT (.lf 9724648 17056096) (.lf 11798626 20743166))) (.lf 15988147 28124169)) (.spT (.spC (.spT (.lf 9705674 17006990) (.lf 11775604 20686867)) (.spT (.lf 9650288 16964792) (.lf 11764160 20641092))) (.lf 15956950 28030580))) (.spC (.spT (.spC (.spT (.lf 9626773 16917604) (.lf 11735495 20584946)) (.spT (.lf 9612720 16865851) (.lf 11718363 20527839))) (.lf 15925815 27937173)) (.spT (.spC (.spT (.lf 9593963 16779815) (.lf 11695498 20480344)) (.spT (.lf 9579937 16733929) (.lf 11678399 20429048))) (.lf 15894740 27828411))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9561679 16686768) (.lf 11656142 20374845)) (.spT (.lf 9547680 16640970) (.lf 11639076 20323646))) (.lf 15864447 27737351)) (.spT (.spC (.spT (.lf 9479034 16553044) (.lf 11610682 20272091)) (.spT (.lf 9515069 16511240) (.lf 11599322 20226648))) (.lf 15841231 27652225))) (.spC (.spT (.spC (.spT (.lf 9496516 16463024) (.lf 11576705 20171187)) (.spT (.lf 9477914 16424933) (.lf 11554028 20125833))) (.lf 15810344 27559609)) (.spT (.spC (.spT (.lf 9418970 16379002) (.lf 11537112 20074484)) (.spT (.lf 9400483 16340968) (.lf 11514468 20029196))) (.lf 15787195 27474731)))) (.spC (.spC (.spT (.spC (.spT (.lf 9346369 16255382) (.lf 11503223 19984943)) (.spT (.lf 9328007 16217510) (.lf 11480624 19939744))) (.lf 15756286 27382002)) (.spT (.spC (.spT (.lf 9318897 16174056) (.lf 11469412 19892654)) (.spT (.lf 9300553 16124932) (.lf 11446834 19836210))) (.lf 15740899 27305067))) (.spC (.spT (.spC (.spT (.lf 9282406 16099642) (.lf 11424499 19803679)) (.spT (.lf 9264097 16039611) (.lf 11401966 19758612))) (.lf 15710185 27212895)) (.spT (.spC (.spT (.lf 9242024 15977662) (.lf 11402207 19719011)) (.spT (.lf 9223795 15940062) (.lf 11379718 19674032))) (.lf 15679531 27136260)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B10_sub_37_p0 c4_B10_sub_37_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B10_sub_37_p2 c4_B10_sub_37_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B10_sub_37_p4 c4_B10_sub_37_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B10_sub_37_p6 c4_B10_sub_37_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B10_sub_37_p8 c4_B10_sub_37_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B10_sub_37_p10 c4_B10_sub_37_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B10_sub_37_p12 c4_B10_sub_37_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B10_sub_37_p14 c4_B10_sub_37_p15))))

private theorem c4_B10_sub_38_p0 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9185074 15887467) (.lf 11359318 19614744)) (.spT (.lf 9176086 15857770) (.lf 11348203 19581399))) (.lf 15664926 27046596)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p1 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9157314 15814394) (.lf 11324987 19530406)) (.spT (.lf 9148440 15774100) (.lf 11314013 19486510))) (.lf 15634360 26970182)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p2 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9130633 15697723) (.lf 11291990 19447016)) (.spT (.lf 9112903 15661151) (.lf 11270064 19403164))) (.lf 15619077 26901446)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p3 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9068794 15590324) (.lf 11269957 19376325)) (.spT (.lf 9051184 15542966) (.lf 11248074 19321616))) (.lf 15588601 26817636)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p4 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9033609 15511205) (.lf 11226233 19282518)) (.spT (.lf 9024813 15471153) (.lf 11215302 19238794))) (.lf 15573481 26749405)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p5 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9016000 15435570) (.lf 11204350 19199531)) (.spT (.lf 8998425 15404685) (.lf 11182509 19161309))) (.lf 15558273 26680967)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p6 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8985265 15371068) (.lf 11166155 19122198)) (.spT (.lf 8976486 15336549) (.lf 11155245 19084014))) (.lf 15543109 26612707)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p7 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8963350 15304465) (.lf 11138920 19046446)) (.spT (.lf 8950201 15271826) (.lf 11122579 19008317))) (.lf 15520363 26536887)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p8 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8936895 15230150) (.lf 11106045 18961087)) (.spT (.lf 8928142 15201171) (.lf 11095167 18928454))) (.lf 15497290 26467587)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p9 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8919423 15173371) (.lf 11084332 18897014)) (.spT (.lf 8858721 15104858) (.lf 11062598 18864413))) (.lf 15482156 26407050)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p10 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8813880 15053435) (.lf 11060556 18812296)) (.spT (.lf 8839887 15028519) (.lf 11039079 18780081))) (.lf 15467077 26339091)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p11 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8832769 14994676) (.lf 11030190 18743217)) (.spT (.lf 8781040 14922780) (.lf 11019344 18710680))) (.lf 15451980 26271153)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p12 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8763828 14891437) (.lf 10997745 18671912)) (.spT (.lf 8755194 14862656) (.lf 10986910 18639406))) (.lf 15436887 26203330)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p13 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8749691 14824795) (.lf 10980005 18599172)) (.spT (.lf 8732635 14805398) (.lf 10958601 18572417))) (.lf 15414296 26143088)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p14 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8724111 14772319) (.lf 10947905 18535661)) (.spT (.lf 8715592 14743920) (.lf 10937213 18503587))) (.lf 15399250 26082906)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_38_p15 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8707085 14716226) (.lf 10926538 18472223)) (.spT (.lf 8690062 14680845) (.lf 10905176 18429500))) (.lf 15384219 26022782)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_38 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9185074 15887467) (.lf 11359318 19614744)) (.spT (.lf 9176086 15857770) (.lf 11348203 19581399))) (.lf 15664926 27046596)) (.spT (.spC (.spT (.lf 9157314 15814394) (.lf 11324987 19530406)) (.spT (.lf 9148440 15774100) (.lf 11314013 19486510))) (.lf 15634360 26970182))) (.spC (.spT (.spC (.spT (.lf 9130633 15697723) (.lf 11291990 19447016)) (.spT (.lf 9112903 15661151) (.lf 11270064 19403164))) (.lf 15619077 26901446)) (.spT (.spC (.spT (.lf 9068794 15590324) (.lf 11269957 19376325)) (.spT (.lf 9051184 15542966) (.lf 11248074 19321616))) (.lf 15588601 26817636)))) (.spC (.spC (.spT (.spC (.spT (.lf 9033609 15511205) (.lf 11226233 19282518)) (.spT (.lf 9024813 15471153) (.lf 11215302 19238794))) (.lf 15573481 26749405)) (.spT (.spC (.spT (.lf 9016000 15435570) (.lf 11204350 19199531)) (.spT (.lf 8998425 15404685) (.lf 11182509 19161309))) (.lf 15558273 26680967))) (.spC (.spT (.spC (.spT (.lf 8985265 15371068) (.lf 11166155 19122198)) (.spT (.lf 8976486 15336549) (.lf 11155245 19084014))) (.lf 15543109 26612707)) (.spT (.spC (.spT (.lf 8963350 15304465) (.lf 11138920 19046446)) (.spT (.lf 8950201 15271826) (.lf 11122579 19008317))) (.lf 15520363 26536887))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8936895 15230150) (.lf 11106045 18961087)) (.spT (.lf 8928142 15201171) (.lf 11095167 18928454))) (.lf 15497290 26467587)) (.spT (.spC (.spT (.lf 8919423 15173371) (.lf 11084332 18897014)) (.spT (.lf 8858721 15104858) (.lf 11062598 18864413))) (.lf 15482156 26407050))) (.spC (.spT (.spC (.spT (.lf 8813880 15053435) (.lf 11060556 18812296)) (.spT (.lf 8839887 15028519) (.lf 11039079 18780081))) (.lf 15467077 26339091)) (.spT (.spC (.spT (.lf 8832769 14994676) (.lf 11030190 18743217)) (.spT (.lf 8781040 14922780) (.lf 11019344 18710680))) (.lf 15451980 26271153)))) (.spC (.spC (.spT (.spC (.spT (.lf 8763828 14891437) (.lf 10997745 18671912)) (.spT (.lf 8755194 14862656) (.lf 10986910 18639406))) (.lf 15436887 26203330)) (.spT (.spC (.spT (.lf 8749691 14824795) (.lf 10980005 18599172)) (.spT (.lf 8732635 14805398) (.lf 10958601 18572417))) (.lf 15414296 26143088))) (.spC (.spT (.spC (.spT (.lf 8724111 14772319) (.lf 10947905 18535661)) (.spT (.lf 8715592 14743920) (.lf 10937213 18503587))) (.lf 15399250 26082906)) (.spT (.spC (.spT (.lf 8707085 14716226) (.lf 10926538 18472223)) (.spT (.lf 8690062 14680845) (.lf 10905176 18429500))) (.lf 15384219 26022782)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B10_sub_38_p0 c4_B10_sub_38_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B10_sub_38_p2 c4_B10_sub_38_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B10_sub_38_p4 c4_B10_sub_38_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B10_sub_38_p6 c4_B10_sub_38_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B10_sub_38_p8 c4_B10_sub_38_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B10_sub_38_p10 c4_B10_sub_38_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B10_sub_38_p12 c4_B10_sub_38_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) c4_B10_sub_38_p14 c4_B10_sub_38_p15))))

private theorem c4_B10_sub_39_p0 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32904099 61920012) (.lf 32904099 61920012)) (.spC (.lf 32775818 61150326) (.lf 32775818 61150326))) (.spC (.spC (.lf 32680169 60448149) (.lf 32680169 60448149)) (.spC (.lf 32616403 59842370) (.lf 32616403 59842370)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_39_p1 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32568951 59320177) (.lf 32568951 59320177)) (.spC (.lf 32553040 58858770) (.lf 32553040 58858770))) (.spC (.spC (.lf 32568951 58445903) (.lf 32568951 58445903)) (.spC (.lf 32584861 58095870) (.lf 32584861 58095870)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_39_p2 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32615380 57780319) (.lf 32615380 57780319)) (.spC (.lf 32695163 57493100) (.lf 32695163 57493100))) (.spC (.spC (.lf 32743033 57237232) (.lf 32743033 57237232)) (.spC (.lf 32839148 57028983) (.lf 32839148 57028983)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_39_p3 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32902913 56836453) (.lf 32902913 56836453)) (.spC (.lf 32999497 56659382) (.lf 32999497 56659382))) (.spC (.spC (.lf 33096396 56530068) (.lf 33096396 56530068)) (.spC (.lf 33225805 56400658) (.lf 33225805 56400658)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_39 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 32904099 61920012) (.lf 32904099 61920012)) (.spC (.lf 32775818 61150326) (.lf 32775818 61150326))) (.spC (.spC (.lf 32680169 60448149) (.lf 32680169 60448149)) (.spC (.lf 32616403 59842370) (.lf 32616403 59842370)))) (.spC (.spC (.spC (.lf 32568951 59320177) (.lf 32568951 59320177)) (.spC (.lf 32553040 58858770) (.lf 32553040 58858770))) (.spC (.spC (.lf 32568951 58445903) (.lf 32568951 58445903)) (.spC (.lf 32584861 58095870) (.lf 32584861 58095870))))) (.spC (.spC (.spC (.spC (.lf 32615380 57780319) (.lf 32615380 57780319)) (.spC (.lf 32695163 57493100) (.lf 32695163 57493100))) (.spC (.spC (.lf 32743033 57237232) (.lf 32743033 57237232)) (.spC (.lf 32839148 57028983) (.lf 32839148 57028983)))) (.spC (.spC (.spC (.lf 32902913 56836453) (.lf 32902913 56836453)) (.spC (.lf 32999497 56659382) (.lf 32999497 56659382))) (.spC (.spC (.lf 33096396 56530068) (.lf 33096396 56530068)) (.spC (.lf 33225805 56400658) (.lf 33225805 56400658)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B10_sub_39_p0 c4_B10_sub_39_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B10_sub_39_p2 c4_B10_sub_39_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9947308 17601983) (.lf 12011843 21261842)) (.spT (.lf 9927955 17550680) (.lf 11988474 21203418))) (.lf 16121404 28555168)) (.spT (.spC (.spT (.lf 9903771 17503151) (.lf 11959271 21146991)) (.spT (.lf 9884447 17405298) (.lf 11935936 21088653))) (.lf 16097823 28452985))) (.spC (.spT (.spC (.spT (.lf 9825086 17344531) (.lf 11920483 21023118)) (.spT (.lf 9805707 17304763) (.lf 11896971 20976094))) (.lf 16050723 28343125)) (.spT (.spC (.spT (.lf 9780328 17245791) (.lf 11866180 20907620)) (.spT (.lf 9761189 17200708) (.lf 11842959 20855371))) (.lf 16019404 28233510)))) (.spC (.spC (.spT (.spC (.spT (.lf 9743550 17106260) (.lf 11821558 20800497)) (.spT (.lf 9724648 17056096) (.lf 11798626 20743166))) (.lf 15988147 28124169)) (.spT (.spC (.spT (.lf 9705674 17006990) (.lf 11775604 20686867)) (.spT (.lf 9650288 16964792) (.lf 11764160 20641092))) (.lf 15956950 28030580))) (.spC (.spT (.spC (.spT (.lf 9626773 16917604) (.lf 11735495 20584946)) (.spT (.lf 9612720 16865851) (.lf 11718363 20527839))) (.lf 15925815 27937173)) (.spT (.spC (.spT (.lf 9593963 16779815) (.lf 11695498 20480344)) (.spT (.lf 9579937 16733929) (.lf 11678399 20429048))) (.lf 15894740 27828411))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9561679 16686768) (.lf 11656142 20374845)) (.spT (.lf 9547680 16640970) (.lf 11639076 20323646))) (.lf 15864447 27737351)) (.spT (.spC (.spT (.lf 9479034 16553044) (.lf 11610682 20272091)) (.spT (.lf 9515069 16511240) (.lf 11599322 20226648))) (.lf 15841231 27652225))) (.spC (.spT (.spC (.spT (.lf 9496516 16463024) (.lf 11576705 20171187)) (.spT (.lf 9477914 16424933) (.lf 11554028 20125833))) (.lf 15810344 27559609)) (.spT (.spC (.spT (.lf 9418970 16379002) (.lf 11537112 20074484)) (.spT (.lf 9400483 16340968) (.lf 11514468 20029196))) (.lf 15787195 27474731)))) (.spC (.spC (.spT (.spC (.spT (.lf 9346369 16255382) (.lf 11503223 19984943)) (.spT (.lf 9328007 16217510) (.lf 11480624 19939744))) (.lf 15756286 27382002)) (.spT (.spC (.spT (.lf 9318897 16174056) (.lf 11469412 19892654)) (.spT (.lf 9300553 16124932) (.lf 11446834 19836210))) (.lf 15740899 27305067))) (.spC (.spT (.spC (.spT (.lf 9282406 16099642) (.lf 11424499 19803679)) (.spT (.lf 9264097 16039611) (.lf 11401966 19758612))) (.lf 15710185 27212895)) (.spT (.spC (.spT (.lf 9242024 15977662) (.lf 11402207 19719011)) (.spT (.lf 9223795 15940062) (.lf 11379718 19674032))) (.lf 15679531 27136260)))))) = true) ∧
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9185074 15887467) (.lf 11359318 19614744)) (.spT (.lf 9176086 15857770) (.lf 11348203 19581399))) (.lf 15664926 27046596)) (.spT (.spC (.spT (.lf 9157314 15814394) (.lf 11324987 19530406)) (.spT (.lf 9148440 15774100) (.lf 11314013 19486510))) (.lf 15634360 26970182))) (.spC (.spT (.spC (.spT (.lf 9130633 15697723) (.lf 11291990 19447016)) (.spT (.lf 9112903 15661151) (.lf 11270064 19403164))) (.lf 15619077 26901446)) (.spT (.spC (.spT (.lf 9068794 15590324) (.lf 11269957 19376325)) (.spT (.lf 9051184 15542966) (.lf 11248074 19321616))) (.lf 15588601 26817636)))) (.spC (.spC (.spT (.spC (.spT (.lf 9033609 15511205) (.lf 11226233 19282518)) (.spT (.lf 9024813 15471153) (.lf 11215302 19238794))) (.lf 15573481 26749405)) (.spT (.spC (.spT (.lf 9016000 15435570) (.lf 11204350 19199531)) (.spT (.lf 8998425 15404685) (.lf 11182509 19161309))) (.lf 15558273 26680967))) (.spC (.spT (.spC (.spT (.lf 8985265 15371068) (.lf 11166155 19122198)) (.spT (.lf 8976486 15336549) (.lf 11155245 19084014))) (.lf 15543109 26612707)) (.spT (.spC (.spT (.lf 8963350 15304465) (.lf 11138920 19046446)) (.spT (.lf 8950201 15271826) (.lf 11122579 19008317))) (.lf 15520363 26536887))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8936895 15230150) (.lf 11106045 18961087)) (.spT (.lf 8928142 15201171) (.lf 11095167 18928454))) (.lf 15497290 26467587)) (.spT (.spC (.spT (.lf 8919423 15173371) (.lf 11084332 18897014)) (.spT (.lf 8858721 15104858) (.lf 11062598 18864413))) (.lf 15482156 26407050))) (.spC (.spT (.spC (.spT (.lf 8813880 15053435) (.lf 11060556 18812296)) (.spT (.lf 8839887 15028519) (.lf 11039079 18780081))) (.lf 15467077 26339091)) (.spT (.spC (.spT (.lf 8832769 14994676) (.lf 11030190 18743217)) (.spT (.lf 8781040 14922780) (.lf 11019344 18710680))) (.lf 15451980 26271153)))) (.spC (.spC (.spT (.spC (.spT (.lf 8763828 14891437) (.lf 10997745 18671912)) (.spT (.lf 8755194 14862656) (.lf 10986910 18639406))) (.lf 15436887 26203330)) (.spT (.spC (.spT (.lf 8749691 14824795) (.lf 10980005 18599172)) (.spT (.lf 8732635 14805398) (.lf 10958601 18572417))) (.lf 15414296 26143088))) (.spC (.spT (.spC (.spT (.lf 8724111 14772319) (.lf 10947905 18535661)) (.spT (.lf 8715592 14743920) (.lf 10937213 18503587))) (.lf 15399250 26082906)) (.spT (.spC (.spT (.lf 8707085 14716226) (.lf 10926538 18472223)) (.spT (.lf 8690062 14680845) (.lf 10905176 18429500))) (.lf 15384219 26022782)))))) = true) ∧
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 32904099 61920012) (.lf 32904099 61920012)) (.spC (.lf 32775818 61150326) (.lf 32775818 61150326))) (.spC (.spC (.lf 32680169 60448149) (.lf 32680169 60448149)) (.spC (.lf 32616403 59842370) (.lf 32616403 59842370)))) (.spC (.spC (.spC (.lf 32568951 59320177) (.lf 32568951 59320177)) (.spC (.lf 32553040 58858770) (.lf 32553040 58858770))) (.spC (.spC (.lf 32568951 58445903) (.lf 32568951 58445903)) (.spC (.lf 32584861 58095870) (.lf 32584861 58095870))))) (.spC (.spC (.spC (.spC (.lf 32615380 57780319) (.lf 32615380 57780319)) (.spC (.lf 32695163 57493100) (.lf 32695163 57493100))) (.spC (.spC (.lf 32743033 57237232) (.lf 32743033 57237232)) (.spC (.lf 32839148 57028983) (.lf 32839148 57028983)))) (.spC (.spC (.spC (.lf 32902913 56836453) (.lf 32902913 56836453)) (.spC (.lf 32999497 56659382) (.lf 32999497 56659382))) (.spC (.spC (.lf 33096396 56530068) (.lf 33096396 56530068)) (.spC (.lf 33225805 56400658) (.lf 33225805 56400658)))))) = true) :=
  ⟨c4_B10_sub_37, c4_B10_sub_38, c4_B10_sub_39⟩
